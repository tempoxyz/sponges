#!/usr/bin/env python3
"""Verify operand-form coverage of our verified Keccak x86-64 ELFs against proved
Janus-vs-sail-x86 equivalence theorems in SailX86CrossCheck/Equiv.lean.

Coverage is keyed on decoded operand form (mnemonic + operand classes: reg/mem/imm/rel/zmm/ymm/xmm/kreg/mask),
not mnemonic alone.

- keccak-permute (KeccakX86/Code.lean, this repo's RustCrypto keccak scalar ELF):
  Requires 100% operand-form coverage (fails non-zero if any operand form is uncovered,
  unproved in Equiv.lean, or unaudited in Audit.lean).
- keccak-avx512 (KeccakAvx/Code.lean, ported AVX-512 reference ELF):
  Scanned and reported honestly with exact covered vs uncovered operand-form counts.
  Pass --strict-avx512 to also require 100% operand-form coverage of keccak-avx512.

Usage:
    python3 -I -B proofs/sail-x86-crosscheck/check_coverage.py [--strict-avx512]
"""
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
SAIL_DIR = os.path.abspath(
    os.environ.get('SAIL_X86_DIR', os.path.join(HERE, '..', '.tools', 'sail-x86'))
)
PINNED_SAIL_REV = '518a8d48c2e6b5d776c0c260022957a08e38ae05'

PERMUTE_CODE_LEAN = os.path.abspath(os.path.join(
    HERE, '..', 'lean-bin-x86', 'keccak-permute', 'KeccakX86', 'Code.lean'
))
AVX512_CODE_LEAN = os.path.abspath(os.path.join(
    HERE, '..', 'lean-bin-x86', 'keccak-avx512', 'KeccakAvx', 'Code.lean'
))
EQUIV_LEAN = os.path.join(HERE, 'SailX86CrossCheck', 'Equiv.lean')
AUDIT_LEAN = os.path.join(HERE, 'Audit.lean')

# Map (mnemonic, operand_form) in AT&T objdump syntax (src, dst) to the exact
# proved Janus-vs-sail-x86 theorem in SailX86CrossCheck/Equiv.lean.
FORM_TO_THEOREM = {
    # MOV (64-bit register, memory, immediate)
    ('mov', 'reg,reg'): 'equiv_mov',
    ('movq', 'reg,reg'): 'equiv_mov',
    ('mov', 'mem,reg'): 'equiv_mov_rm',
    ('movq', 'mem,reg'): 'equiv_mov_rm',
    ('mov', 'reg,mem'): 'equiv_mov_mr',
    ('movq', 'reg,mem'): 'equiv_mov_mr',
    ('mov', 'imm,reg'): 'equiv_mov_ri',
    ('movq', 'imm,reg'): 'equiv_mov_ri',
    ('movabs', 'imm,reg'): 'equiv_mov_ri',
    # XOR (reg<-reg, reg<-mem, mem<-reg)
    ('xor', 'reg,reg'): 'equiv_xor',
    ('xorq', 'reg,reg'): 'equiv_xor',
    ('xor', 'mem,reg'): 'equiv_xor_rm',
    ('xorq', 'mem,reg'): 'equiv_xor_rm',
    ('xor', 'reg,mem'): 'equiv_xor_mr',
    ('xorq', 'reg,mem'): 'equiv_xor_mr',
    # AND (reg<-reg, reg<-mem)
    ('and', 'reg,reg'): 'equiv_and',
    ('andq', 'reg,reg'): 'equiv_and',
    ('and', 'mem,reg'): 'equiv_and_rm',
    ('andq', 'mem,reg'): 'equiv_and_rm',
    # OR (reg<-reg)
    ('or', 'reg,reg'): 'equiv_or',
    ('orq', 'reg,reg'): 'equiv_or',
    # NOT (reg)
    ('not', 'reg'): 'equiv_not',
    ('notq', 'reg'): 'equiv_not',
    # ROL / ROR (reg<-imm, mem<-imm)
    ('rol', 'imm,reg'): 'equiv_rol',
    ('rolq', 'imm,reg'): 'equiv_rol',
    ('rol', 'imm,mem'): 'equiv_rol_mi',
    ('rolq', 'imm,mem'): 'equiv_rol_mi',
    ('ror', 'imm,reg'): 'equiv_ror',
    ('rorq', 'imm,reg'): 'equiv_ror',
    # ADD / SUB / CMP
    ('add', 'reg,reg'): 'equiv_add',
    ('addq', 'reg,reg'): 'equiv_add',
    ('add', 'imm,reg'): 'equiv_add_ri',
    ('addq', 'imm,reg'): 'equiv_add_ri',
    ('sub', 'reg,reg'): 'equiv_sub',
    ('subq', 'reg,reg'): 'equiv_sub',
    ('sub', 'imm,reg'): 'equiv_sub_ri',
    ('subq', 'imm,reg'): 'equiv_sub_ri',
    ('cmp', 'reg,reg'): 'equiv_cmp',
    ('cmpq', 'reg,reg'): 'equiv_cmp',
    # LEA / PUSH / POP / RET / NOP
    ('lea', 'mem,reg'): 'equiv_lea',
    ('leaq', 'mem,reg'): 'equiv_lea',
    ('push', 'reg'): 'equiv_push',
    ('pushq', 'reg'): 'equiv_push',
    ('pop', 'reg'): 'equiv_pop',
    ('popq', 'reg'): 'equiv_pop',
    ('ret', ''): 'equiv_ret',
    ('retq', ''): 'equiv_ret',
    ('nop', ''): 'equiv_nop',
    ('nopl', 'mem'): 'equiv_nop',
    ('nopw', 'mem'): 'equiv_nop',
    # JCC (all 16 condition codes, rel target)
    **{(cc, 'rel'): 'equiv_jcc' for cc in (
        'je', 'jne', 'jz', 'jnz', 'jb', 'jae', 'jbe', 'ja',
        'jl', 'jge', 'jle', 'jg', 'jo', 'jno', 'js', 'jns', 'jp', 'jnp',
    )},
    # AVX-512 EVEX (unmasked 512-bit reg-reg / reg-imm forms only)
    ('vpternlogq', 'imm,zmm,zmm,zmm'): 'equiv_vpternlogq',
    ('vprolq', 'imm,zmm,zmm'): 'equiv_vprolq',
    ('vpxorq', 'zmm,zmm,zmm'): 'equiv_vpxorq',
    ('vmovdqu64', 'zmm,zmm'): 'equiv_vmovdqu64',
}


def parse_code_bytes(path):
    src = open(path, 'r', encoding='utf-8').read()
    m = re.search(r'def code : List Nat := \[(.*?)\]', src, re.S)
    if not m:
        raise RuntimeError(f'Could not find def code in {path}')
    return bytes(int(tok, 16) for tok in re.findall(r'0x[0-9a-fA-F]{2}', m.group(1)))


def parse_proved_theorems(path):
    src = open(path, 'r', encoding='utf-8').read()
    return set(re.findall(r'^theorem\s+(equiv_\w+)\b', src, re.M))


def parse_audited_theorems(path):
    src = open(path, 'r', encoding='utf-8').read()
    return set(re.findall(r'^#print axioms SailX86CrossCheck\.(equiv_\w+)\b', src, re.M))


def classify_operand(op):
    op = op.strip()
    if not op:
        return ''
    mask = ''
    if '{' in op:
        op, rest = op.split('{', 1)
        mask = '{' + rest
    if op.startswith('$'):
        return 'imm' + mask
    if '(' in op or op.startswith('*'):
        return 'mem' + mask
    if op.startswith('%zmm'):
        return 'zmm' + mask
    if op.startswith('%ymm'):
        return 'ymm' + mask
    if op.startswith('%xmm'):
        return 'xmm' + mask
    if op.startswith('%k'):
        return 'kreg' + mask
    if op.startswith('%'):
        # Distinguish 64-bit GPRs vs 8/16/32-bit sub-registers so narrow forms
        # (like `mov $0x1f,%cl`) are not falsely matched by 64-bit theorems.
        reg = op[1:]
        if reg in ('rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rbp', 'rsp',
                   'r8', 'r9', 'r10', 'r11', 'r12', 'r13', 'r14', 'r15'):
            return 'reg' + mask
        return 'subreg' + mask
    if re.match(r'^(0x)?[0-9a-fA-F]+$', op):
        return 'rel' + mask
    return op + mask


def split_operands(ops):
    ops = re.sub(r'\s*#.*$', '', ops).strip()
    if not ops:
        return []
    toks, cur, depth = [], '', 0
    for ch in ops:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == ',' and depth == 0:
            toks.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        toks.append(cur.strip())
    return toks


def disassemble_forms(code_bytes):
    with tempfile.NamedTemporaryFile(suffix='.bin', delete=False) as f:
        f.write(code_bytes)
        tmp = f.name
    try:
        out = subprocess.check_output(
            ['objdump', '-D', '-b', 'binary', '-m', 'i386:x86-64', tmp],
            text=True,
        )
    finally:
        os.unlink(tmp)
    forms = []
    for line in out.splitlines():
        m = re.match(r'\s+[0-9a-f]+:\t[0-9a-f ]+?\t(.+)', line)
        if not m:
            continue
        asm = m.group(1).strip()
        # Handle multi-byte prefixed NOPs like "data16 data16 data16 cs nopw 0x0(%rax,%rax,1)"
        while asm.startswith(('data16 ', 'cs ', 'ds ', 'es ', 'ss ', 'fs ', 'gs ', 'rep ', 'repz ', 'repne ')):
            prefix, rest = asm.split(None, 1)
            if rest.startswith(('nop', 'data16 ', 'cs ')):
                asm = rest
            else:
                break
        parts = asm.split(None, 1)
        mn = parts[0]
        ops = split_operands(parts[1]) if len(parts) > 1 else []
        form = ','.join(classify_operand(o) for o in ops)
        forms.append((mn, form))
    return forms


def check_target(label, code_path, proved, audited, require_full):
    code_bytes = parse_code_bytes(code_path)
    forms = disassemble_forms(code_bytes)
    counts = Counter(forms)

    uncovered = []
    missing_proof = []
    missing_audit = []
    for key, cnt in sorted(counts.items()):
        thm = FORM_TO_THEOREM.get(key)
        if thm is None:
            uncovered.append((key, cnt))
        else:
            if thm not in proved:
                missing_proof.append((key, thm))
            if thm not in audited:
                missing_audit.append((key, thm))

    total = len(forms)
    covered = total - sum(cnt for _, cnt in uncovered)
    cov_forms = len(counts) - len(uncovered)

    print(f'=== {label}: {len(code_bytes)} bytes, {total} instructions, {len(counts)} unique operand forms ===')
    for (mn, form), cnt in counts.most_common():
        thm = FORM_TO_THEOREM.get((mn, form))
        sig = f'{mn} {form}'.strip()
        status = f'SailX86CrossCheck.{thm}' if thm else 'UNCOVERED'
        print(f'  {sig:36s} {cnt:4d}  ->  {status}')

    if missing_proof:
        print(f'FAIL ({label}): mapped theorems missing from Equiv.lean:', missing_proof)
        return False
    if missing_audit:
        print(f'FAIL ({label}): mapped theorems missing from Audit.lean:', missing_audit)
        return False

    if uncovered:
        print(f'SUMMARY ({label}): {covered}/{total} instructions ({cov_forms}/{len(counts)} operand forms) covered; '
              f'{total - covered}/{total} instructions ({len(uncovered)} operand forms) UNCOVERED')
        if require_full:
            print(f'FAIL ({label}): uncovered operand forms:', uncovered)
            return False
    else:
        print(f'PASS ({label}): 100% operand-form coverage ({covered}/{total} instructions, '
              f'{cov_forms}/{len(counts)} operand forms, {len(proved)} proved & audited theorems)')
    return True


def main():
    strict_avx512 = '--strict-avx512' in sys.argv[1:]
    if os.path.isdir(SAIL_DIR):
        try:
            rev = subprocess.check_output(['git', '-C', SAIL_DIR, 'rev-parse', 'HEAD'], text=True).strip()
            match = 'matches pinned' if rev == PINNED_SAIL_REV else f'differs from pinned {PINNED_SAIL_REV}'
            print(f'sail-x86 checkout: {SAIL_DIR} ({rev[:12]}, {match})')
        except Exception:
            print(f'sail-x86 checkout: {SAIL_DIR}')
    else:
        print(f'sail-x86 checkout: not present at {SAIL_DIR} (run proofs/scripts/setup-sail-x86.sh or set SAIL_X86_DIR)')

    proved = parse_proved_theorems(EQUIV_LEAN)
    audited = parse_audited_theorems(AUDIT_LEAN)

    ok_perm = check_target('keccak-permute', PERMUTE_CODE_LEAN, proved, audited, require_full=True)
    ok_avx = check_target('keccak-avx512', AVX512_CODE_LEAN, proved, audited, require_full=strict_avx512)
    return 0 if (ok_perm and ok_avx) else 1


if __name__ == '__main__':
    sys.exit(main())
