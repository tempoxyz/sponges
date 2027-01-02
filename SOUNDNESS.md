# Keccak Proof Soundness & TCB Ledger

This ledger classifies every backend and verification claim in `tempoxyz/sponges` (`keccak`)
using explicit categories so reviewers can distinguish kernel-checked theorems from models,
tests, and unverified assembly.

## Categories

| Term | Meaning |
|---|---|
| **proved** | Accepted by Lean 4's kernel from only `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero custom axioms, no `native_decide`/`bv_decide`). |
| **tested** | Exercised against FIPS 202 / NIST KAT vectors and differential cross-backend checks. |
| **unverified** | Hand-written code (Rust or assembly) with no machine-code or MIR equivalence proof. |

## Backend & Claim Inventory

| Component | Status | Location | Scope & Limitations |
|---|---|---|---|
| Portable scalar `f1600` (`soft`) | **tested** | `keccak/src/backends/soft.rs` | Pure Rust reference backend; cross-checked against FIPS 202 KATs and all SIMD backends. |
| Portable SIMD (`simd128`/`256`/`512`) | **tested** | `keccak/src/backends/simd.rs` | Nightly `portable_simd` backend; differentially tested against `soft`. |
| x86-64 AVX2 4-way (`times4`) | **tested** | `keccak/src/backends/x86/times4.rs` | Rust `core::arch::x86_64` intrinsics; trusts `rustc`/LLVM codegen. |
| x86-64 AVX-512 8-way intrinsics (`times8`) | **tested** | `keccak/src/backends/x86/times8.rs` | Rust `core::arch::x86_64` intrinsics (`avx512f`/`avx512vl`); trusts `rustc`/LLVM codegen. |
| x86-64 AVX-512 8-way hand-written asm (`times8_asm`) | **unverified** (TCB) | `keccak/src/backends/x86/times8_asm.rs` | Fork-only `global_asm!` kernel (`b3/avx512-asm-times8`). **Not formally verified** against a Lean x86-64 ISA model; differentially tested against `soft`/`times8`. Keep out of upstream/minimal-TCB builds unless verified via Lean-emitted asm (e.g., `verified-garbage` `Emit.lean` model) or Janus ELF proof. |
| AArch64 ARMv8.2-SHA3 (`aarch64_sha3`) | **tested** | `keccak/src/backends/aarch64_sha3.rs` | Rust `core::arch::aarch64` SHA3 intrinsics (`eor3`, `rax1`, `xar`, `bcax`); trusts `rustc`/LLVM codegen. |
| Pure Lean Keccak-f[1600] / SHAKE128 / SHAKE256 | **proved** (separate branch/repo) | `origin/lean/keccak-proofs` & `Verified-zkEVM/VCVio` `VCVio/Algorithms/Keccak.lean` | Specification-level Lean implementation; does not currently emit or verify the Rust/asm backends above. |

## Trusted Computing Base (TCB)

1. `rustc` / LLVM codegen for `soft`, `simd`, `x86/times4`, `x86/times8`, and `aarch64_sha3`.
2. Hand-written x86-64 `global_asm!` in `keccak/src/backends/x86/times8_asm.rs` (when on `b3/avx512-asm-times8`).
3. Runtime CPU feature detection (`cpufeatures`) and optional test-only `KECCAK_CPU_FEATURES` override (`cpu-features-env` feature).
4. Hardware microarchitecture (AArch64 `PSTATE.DIT` / x86-64 `MXCSR` MCDT are not toggled by `keccak`; callers processing secret inputs must enforce them).
