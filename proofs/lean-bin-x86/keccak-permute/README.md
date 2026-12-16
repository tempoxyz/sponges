# x86-64 binary proof: `keccak::backends::soft::keccak_p::<u64, 24>` (`keccak_f1600_entry`)

A Lean 4 proof, over the Janus x86-64 semantics, that the 1,396 bytes (349 instructions) of
`keccak_f1600_entry` in a reproducibly built static x86-64 ELF from this repository's `keccak`
crate compute `Spec.Keccak.permute` (FIPS 202 Keccak-f[1600]) on the 25-lane state, and execute
with a secret-independent instruction and memory-address trace (`permute_ct_trace`).

- Fixture: `fixture/` (links `../../../../keccak`), built by `build.sh` with `rustc 1.99.0`,
  `-C target-cpu=x86-64 -C target-feature=-avx,-avx2 --cfg keccak_backend="soft"`, static non-PIE.
  Load-image SHA-256 (allocated sections) `7489b0c5ebd4fdfb706062de42a361a44122eefcc6c852abd8af514545f7ee5c`,
  symbol at `0x2012a0`, 1,396 bytes, 349 instructions; hashes in `fixture.json`.
- `KeccakX86/Code.lean` is generated from the ELF by `gen/emit_lean.py` (code and `.rodata`).
- `KeccakX86/Spec.lean` is a verbatim copy of the Keccak part of `proofs/lean/Spec/Shake256.lean`.
- `KeccakX86/Expr.lean`, `Machine.lean`, `Segments.lean`: symbolic executor over 64-bit lane
  expressions; `checkAll_ok` (`decide +kernel`) checks every straight-line segment against the spec.
- `KeccakX86/Sound.lean`, `Main.lean`, `CtTrace.lean`, `Example.lean`: `permute_correct`,
  `permute_nonvacuous`, `permute_ct_trace`, `permute_trace_det`.

Axioms: `propext`, `Quot.sound`, `Classical.choice` only; no `sorry`, `native_decide`, or `bv_decide`.

Run `python3 -I -B check.py` to rebuild twice, compare hashes, regenerate `Code.lean`, check the
spec copy, run the bytes natively against a Python FIPS 202 reference, build the Lean project,
audit axioms, and run negative controls (including an unmutated baseline temp build).
