# x86-64 Machine-Code Verification (`lean-bin-x86`)

Formal machine-code proofs of compiled x86-64 Linux ELF Keccak binaries, checked in Lean 4
(`v4.34.1`) against the pinned **Janus** x86-64 ISA semantics
([`Giulio2002/Janus`](https://github.com/Giulio2002/Janus) @ `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`, MIT).

Each suite has a fail-closed `check.py`:
1. Reproducible double-build of a static, no-PIE `no_std` x86-64 fixture ELF against this repo's
   `keccak` crate (`rustc 1.99.0`), checking loaded-image and code/`.rodata` hashes.
2. Exact code and `.rodata` byte binding against Lean `Code.lean`.
3. Verbatim comparison of the Keccak specification block against `proofs/lean/Spec/Shake256.lean`.
4. `lake build`, standard-axiom-only audit (zero `sorry`, `axiom`, `native_decide`, `bv_decide`),
   and negative controls (verified by first building an unmutated temp copy with absolute Janus
   path, then confirming each mutation fails inside `KeccakX86` / `KeccakAvx`).

## Suites

| Directory | Target | ISA | Main proved theorems |
|---|---|---|---|
| `keccak-permute/` | **This repo's** `keccak::backends::soft::keccak_p::<u64, 24>` (`keccak_f1600_entry`, 1,396 B, 349 insns, load SHA-256 `7489b0c5…`) | x86-64 scalar | `KeccakX86.{permute_correct, permute_nonvacuous, permute_ct_trace, permute_trace_det}` |
| `keccak-avx512/` | **Ported reference ELF** `slhdsa::shake256::stream_x86::absorb` (1,172 B, 180 EVEX insns, load SHA-256 `9dc57c5d…`, code SHA-256 `ab144cd6…`); fixture builds this repo's `keccak` AVX-512 backend (`keccak_f1600_avx512_entry`, load SHA-256 `1eb705cb…`) | x86-64 + AVX-512F | `KeccakAvx.{absorb_correct, absorb_nonvacuous, runA_sound, aexec_sound, checkB_ok}` |
