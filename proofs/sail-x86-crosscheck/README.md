# Janus vs `shina-lab/sail-x86` Cross-Check

Formal Lean 4 (`v4.34.1`) cross-check proving that **Janus**'s `Janus.Amd64` operational semantics
(`Giulio2002/Janus` @ `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`) agree with
**`shina-lab/sail-x86`** (`518a8d48c2e6b5d776c0c260022957a08e38ae05`) on every instruction class
executed by our verified Keccak x86-64 ELF(s):

- **Scalar (16 classes)**: `MOV`, `XOR`, `AND`, `OR`, `NOT`, `ROL`, `ROR`, `ADD`, `SUB`, `CMP`, `JCC` (all 16 condition codes), `LEA`, `PUSH`, `POP`, `RET`, `NOP`
- **AVX-512 EVEX (4 classes)**: `VPTERNLOGQ`, `VPROLQ`, `VPXORQ`, `VMOVDQU64`

## Verification

```bash
export PATH="$HOME/.elan/bin:$PATH"
(cd proofs/sail-x86-crosscheck && lake build && lake env lean Audit.lean)
python3 -I -B proofs/sail-x86-crosscheck/check_coverage.py
```
