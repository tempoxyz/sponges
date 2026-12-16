# Formal Verification Proofs (`proofs/`)

Lean 4 proofs for Keccak-f[1600] / Keccak-p[1600, 24] functional equivalence, Aeneas-extracted
Rust refinement, x86-64/AArch64 machine-code verification, binary constant-time trace verification,
and Janus-vs-`sail-x86` ISA cross-checking.

All headline theorems are kernel-checked and depend **only** on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, `admit`, `axiom`, `opaque`,
`native_decide`, or `bv_decide`.

## Suite Inventory & Exact Target Bindings

| Directory | Lean Toolchain | Bound Target | Binding Status |
|---|---|---|---|
| `proofs/lean/` | `v4.34.1` | `keccak` algorithms (`Spec.Keccak`, single-state, 4/8-wide parallel, first-block) | Pure functional spec & refinement proofs for this repo's `keccak` crate |
| `proofs/lean-extracted/` | `v4.36.0` | This repo's `keccak` crate extracted via patched Aeneas (zero opaque defs) | Directly extracted from `keccak/src/` and proved equivalent to `Spec.Keccak` |
| `proofs/lean-bin-x86/keccak-permute/` | `v4.34.1` | This repo's `keccak` crate (`keccak_f1600_entry` = `keccak::backends::soft::keccak_p::<u64, 24>`) | Directly bound to reproducibly built ELF: load SHA-256 `7489b0c5ebd4fdfb706062de42a361a44122eefcc6c852abd8af514545f7ee5c`, code SHA-256 `63d76f638e8606ba89dc318b14d7922ffad6de240d1e524084708872f3ea2b13` (1,396 B, 349 insns); functional correctness + constant-time trace |
| `proofs/sail-x86-crosscheck/` | `v4.34.1` | Janus (`119fccca`) vs `shina-lab/sail-x86` (`518a8d48`) | **100% decoded operand-form coverage (19/19 forms, 349/349 insns)** of `keccak-permute`; plus 4 EVEX kernels (partial coverage of `keccak-avx512`, itemized honestly by `check_coverage.py`) |
| `proofs/lean-bin-x86/keccak-avx512/` | `v4.34.1` | Ported AVX-512 reference ELF (`slhdsa::shake256::stream_x86::absorb`) | `fixture/` builds reproducibly against this repo's `keccak` AVX-512 backend (`keccak_f1600_avx512_entry`, load SHA-256 `1eb705cb867616ef67122583bbab65f803b5974462308aef35f4fde6fda97a42`). `KeccakAvx/Code.lean` proves the pinned reference ELF (load SHA-256 `9dc57c5d3b730611fe14c2763c7b2ddf63b01d03d78c528daa974afa617b6cd1`, code SHA-256 `ab144cd6b35d4931af557a834ec76bf8f50695f8f61ab180d355bd245c11ea7f`, rodata SHA-256 `3a0910033817a937b0b6803b2b4c538cf466d8eece71fabc7cbdc7552b53da1a`, 1,172 B, 180 insns) — not yet re-bound to `keccak::backends::x86::times4::p1600_avx512_single` |
| `proofs/lean-bin/` | `v4.34.1` | Ported AArch64 reference ELF (`bin/keccak-driver.elf`, `slhdsa::shake256::permute`) | `driver/` builds cleanly as a standalone crate against this repo's `keccak` crate. `KeccakBin/Code.lean` proves the pinned AArch64 reference ELF `bin/keccak-driver.elf` (SHA-256 `8a20c03b3bef14a3771af25a5ef400051e352426fc2fc6cac4f4fffb223b7494`, 244 insns) via DeepMind `arm64-semantics` |

## Setup & Verification

```bash
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

# Fetch pinned proof dependencies (Janus, patched Aeneas, sail-x86, code-verification)
sh proofs/scripts/setup-janus.sh
sh proofs/scripts/setup-aeneas-lean.sh
sh proofs/scripts/setup-sail-x86.sh
sh proofs/scripts/setup-prooflib.sh

# Build and axiom-audit all suites
sh proofs/scripts/check-lean.sh --all

# Full end-to-end x86-64 checks (reproducible fixture builds, native tests, axiom audits, negative controls)
python3 -I -B proofs/lean-bin-x86/keccak-permute/check.py
python3 -I -B proofs/lean-bin-x86/keccak-avx512/check.py
```
