#!/usr/bin/env python3
"""Verify 100% opcode coverage of the verified RustCrypto keccak x86-64 ELF against
proved Janus-vs-sail-x86 equivalence theorems in SailX86CrossCheck/Equiv.lean.

Usage:
    python3 -I -B proofs/sail-x86-crosscheck/check_coverage.py
"""
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
CODE_LEAN = os.path.abspath(os.path.join(
    HERE, '..', 'lean-bin-x86', 'keccak-permute', 'KeccakX86', 'Code.lean'
))
EQUIV_LEAN = os.path.join(HERE, 'SailX86CrossCheck', 'Equiv.lean')
AUDIT_LEAN = os.path.join(HERE, 'Audit.lean')

# Map every objdump x86-64 mnemonic to its proved Janus-vs-sail-x86 theorem.
OPCODE_TO_THEOREM = {
    'mov': 'equiv_mov',
    'movq': 'equiv_mov',
    'xor': 'equiv_xor',
    'xorq': 'equiv_xor',
    'and': 'equiv_and',
    'andq': 'equiv_and',
    'or': 'equiv_or',
    'orq': 'equiv_or',
    'not': 'equiv_not',
    'notq': 'equiv_not',
    'rol': 'equiv_rol',
    'rolq': 'equiv_rol',
    'ror': 'equiv_ror',
    'rorq': 'equiv_ror',
    'add': 'equiv_add',
    'addq': 'equiv_add',
    'sub': 'equiv_sub',
    'subq': 'equiv_sub',
    'cmp': 'equiv_cmp',
    'cmpq': 'equiv_cmp',
    'lea': 'equiv_lea',
    'leaq': 'equiv_lea',
    'push': 'equiv_push',
    'pushq': 'equiv_push',
    'pop': 'equiv_pop',
    'popq': 'equiv_pop',
    'ret': 'equiv_ret',
    'retq': 'equiv_ret',
    'nop': 'equiv_nop',
    'nopl': 'equiv_nop',
    'nopw': 'equiv_nop',
    'je': 'equiv_jcc',
    'jne': 'equiv_jcc',
    'jz': 'equiv_jcc',
    'jnz': 'equiv_jcc',
    'jb': 'equiv_jcc',
    'jae': 'equiv_jcc',
    'jbe': 'equiv_jcc',
    'ja': 'equiv_jcc',
    'jl': 'equiv_jcc',
    'jge': 'equiv_jcc',
    'jle': 'equiv_jcc',
    'jg': 'equiv_jcc',
    'jo': 'equiv_jcc',
    'jno': 'equiv_jcc',
    'js': 'equiv_jcc',
    'jns': 'equiv_jcc',
    'jp': 'equiv_jcc',
    'jnp': 'equiv_jcc',
    'vpternlogq': 'equiv_vpternlogq',
    'vprolq': 'equiv_vprolq',
    'vpxorq': 'equiv_vpxorq',
    'vmovdqu64': 'equiv_vmovdqu64',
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


def disassemble(code_bytes):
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
    insns = []
    for line in out.splitlines():
        m = re.match(r'\s+[0-9a-f]+:\t[0-9a-f ]+?\t(\S+)', line)
        if m:
            insns.append(m.group(1))
    return insns


def main():
    code_bytes = parse_code_bytes(CODE_LEAN)
    proved = parse_proved_theorems(EQUIV_LEAN)
    audited = parse_audited_theorems(AUDIT_LEAN)
    insns = disassemble(code_bytes)
    counts = Counter(insns)

    uncovered = []
    missing_proof = []
    missing_audit = []
    for mn, cnt in sorted(counts.items()):
        thm = OPCODE_TO_THEOREM.get(mn)
        if thm is None:
            uncovered.append((mn, cnt))
        else:
            if thm not in proved:
                missing_proof.append((mn, thm))
            if thm not in audited:
                missing_audit.append((mn, thm))

    total = len(insns)
    covered = total - sum(cnt for _, cnt in uncovered)
    print(f'Code.lean: {len(code_bytes)} bytes, {total} instructions, {len(counts)} unique mnemonics')
    for mn, cnt in counts.most_common():
        thm = OPCODE_TO_THEOREM.get(mn, 'UNCOVERED')
        print(f'  {mn:12s} {cnt:4d}  ->  SailX86CrossCheck.{thm}')

    if uncovered:
        print('FAIL: uncovered opcodes:', uncovered)
        return 1
    if missing_proof:
        print('FAIL: mapped theorems missing from Equiv.lean:', missing_proof)
        return 1
    if missing_audit:
        print('FAIL: mapped theorems missing from Audit.lean:', missing_audit)
        return 1

    print(f'PASS: 100% opcode coverage ({covered}/{total} instructions, {len(proved)} proved & audited theorems)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
