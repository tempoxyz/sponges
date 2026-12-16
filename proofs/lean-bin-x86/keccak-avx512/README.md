# x86-64 AVX-512 binary proof (`KeccakAvx`)

**Status: complete for the pinned reference ELF (`slhdsa::shake256::stream_x86::absorb`); fixture
updated to build this repo's `keccak` AVX-512 backend.**

> **Target-binding note:** `KeccakAvx/Code.lean` and `KeccakAvx.absorb_correct` prove the pinned
> reference AVX-512 ELF for `slhdsa::shake256::stream_x86::absorb` (load SHA-256
> `9dc57c5d3b730611fe14c2763c7b2ddf63b01d03d78c528daa974afa617b6cd1`, code SHA-256
> `ab144cd6b35d4931af557a834ec76bf8f50695f8f61ab180d355bd245c11ea7f`, `.rodata` SHA-256
> `3a0910033817a937b0b6803b2b4c538cf466d8eece71fabc7cbdc7552b53da1a`, 1,172 B, 180 EVEX insns).
> This repository's `keccak` crate provides `p1600_avx512_single` / `p1600_avx512` (not SHAKE256
> `absorb`); `fixture/` and `build.sh` compile this repo's `keccak` AVX-512 backend cleanly and
> reproducibly (`keccak_f1600_avx512_entry`, load SHA-256
> `1eb705cb867616ef67122583bbab65f803b5974462308aef35f4fde6fda97a42`, 1,836 B, 283 insns), while
> `KeccakAvx` remains bound to the pinned reference ELF until a dedicated proof for
> `p1600_avx512_single` is written.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, `native_decide`, or `bv_decide`.

## Checking

`python3 -I -B check.py` rebuilds this repo's `keccak` AVX-512 fixture twice and checks its hashes
against `fixture.json["fixture_build"]`, verifies `KeccakAvx/Code.lean` matches
`fixture.json["proved_reference_elf"]`, checks `Spec.lean` verbatim, builds the Lean project,
audits headline axioms, scans for forbidden constructs, and runs negative controls (with an
unmutated temp baseline build).
