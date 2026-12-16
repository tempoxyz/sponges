# Upstream PR Plan (Keccak)

The full cross-repo upstream PR plan (covering `keccak`, `slh-dsa`, and `ml-dsa`, including dual-machine Intel Xeon 8488C and AMD EPYC Zen 4 benchmarks, dependency order, and proof status) lives in `tempoxyz/signatures`:

- [`UPSTREAM.md` on `tempoxyz/signatures` (`pq/main`)](https://github.com/tempoxyz/signatures/blob/pq/main/UPSTREAM.md)

## Keccak Upstream-Ready Branches (base: `RustCrypto/sponges` `master` `2c0e67a`, keccak 0.2.3)

1. [`upstream/keccak/avx512-times8`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/avx512-times8) (`7968b89`) — 8-state AVX-512F parallel backend (+265/-25, `unsafe`: yes) — **ready**
2. [`upstream/keccak/par-lanes`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/par-lanes) (`8636b60`) — lane-sliced parallel API `ParLanes1600` (+142/-0, `unsafe`: yes) — **needs maintainer decision** (public API shape)
3. [`upstream/keccak/first-block`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/first-block) (`0c35c4a`) — parallel first-block sponge helper (+206/-4, `unsafe`: yes) — **needs maintainer decision** (public API shape)
4. [`upstream/keccak/two-rounds-unroll`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/two-rounds-unroll) (`b7c1a70`) — two rounds per loop iteration in x86 backends (+15/-3, `unsafe`: no) — **ready** (after K1–K3)

End-state branch (all 4 branches + Lean 4 proofs & CI): `pq/main`.
Immutable audit reference tag: `audit-ref/keccak-first-block` (`9ea7f77`).
