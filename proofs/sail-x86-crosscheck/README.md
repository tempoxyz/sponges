# Janus vs `shina-lab/sail-x86` Cross-Check

Formal Lean 4 (`v4.34.1`) cross-check proving that **Janus**'s `Janus.Amd64` operational semantics
(`Giulio2002/Janus` @ `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`) agree with
**`shina-lab/sail-x86`** (`518a8d48c2e6b5d776c0c260022957a08e38ae05`).

## Coverage

- **`keccak-permute` (`keccak_f1600_entry`, this repo's RustCrypto `keccak` scalar ELF)**:
  **100% decoded operand-form coverage (19/19 operand forms, 349/349 instructions)** — including
  register-register, register-memory, memory-register, register-immediate, and RMW memory forms:
  `MOV` (`r←r`, `r←m`, `m←r`, `r←imm`), `XOR` (`r←r`, `r←m`, `m←r`), `AND` (`r←r`, `r←m`),
  `NOT` (`r`), `ROL` (`r←imm`, `m←imm`), `ADD` (`r←r`, `r←imm`), `SUB` (`r←r`, `r←imm`),
  `PUSH`, `POP`, `JCC` (all 16 condition codes), `RET`, `NOP`
  (plus `OR`, `ROR`, `CMP`, `LEA`).
- **`keccak-avx512` (ported reference AVX-512 ELF)**:
  Four core EVEX kernels are cross-checked (`VPTERNLOGQ`, `VPROLQ`, `VPXORQ`, unmasked reg-reg
  `VMOVDQU64`). Other AVX-512/VEX/scalar forms executed by `keccak-avx512` (such as `vpermq`,
  `vpermt2q`, `vprolvq`, `vmovdqa64`, masked `vmovdqu64`, `kmovw`, `vpblendd`, `vshufi64x2`,
  `vinserti*`, `mul`, `shr`, `test`, `vzeroupper`) do **not** yet have Sail-x86 equivalence
  theorems and are explicitly itemized as uncovered by `check_coverage.py`.

## Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
sh proofs/scripts/setup-sail-x86.sh
(cd proofs/sail-x86-crosscheck && lake build && lake env lean Audit.lean)
python3 -I -B proofs/sail-x86-crosscheck/check_coverage.py
```
