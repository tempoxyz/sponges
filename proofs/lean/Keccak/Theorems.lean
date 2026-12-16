import Keccak.SingleState
import Keccak.Parallel
import Keccak.FirstBlock

/-!
# Headline Keccak-f[1600] refinement theorems

Collects the top-level functional refinement theorems audited by
`proofs/scripts/check-lean.sh`:

1. Single-state Keccak-f[1600] (`soft_f1600_eq_spec`) and Keccak-p[1600, rounds] (`soft_p1600_eq_spec`)
2. 2-round-unrolled loop equivalence (`f1600_two_rounds_eq`, `p1600_two_rounds_eq`)
3. 4-way AVX2 lane-sliced & transposed parallel permutation (`times4_lanes_eq_spec`, `times4_eq_spec`, `avx512_single_eq_spec`)
4. 8-way AVX-512F lane-sliced & transposed parallel permutation (`times8_lanes_eq_spec`, `times8_eq_spec`)
5. First-block sponge absorption (`first_block_eq_spec`, `first_block_avx2_eq_spec`, `first_block_avx512_eq_spec`)
-/

namespace Keccak.Theorems

open Spec.Keccak
open Keccak.SingleState
open Keccak.Parallel
open Keccak.FirstBlock

theorem soft_round_eq_spec (a : State) (rcVal : Lane) :
    softRound a rcVal = Spec.Keccak.round a rcVal :=
  Keccak.SingleState.softRound_eq_spec a rcVal

theorem soft_p1600_eq_spec (rounds : Nat) (a : State) :
    softKeccakP rounds a = specKeccakP rounds a :=
  Keccak.SingleState.softKeccakP_eq_spec rounds a

theorem soft_f1600_eq_spec (a : State) :
    softF1600 a = Spec.Keccak.permute a :=
  Keccak.SingleState.softF1600_eq_spec a

theorem p1600_two_rounds_eq (rounds : Nat) (a : State) :
    p1600TwoRounds rounds a = specKeccakP rounds a :=
  Keccak.SingleState.p1600_two_rounds_eq rounds a

theorem f1600_two_rounds_eq (a : State) :
    f1600TwoRounds a = Spec.Keccak.permute a :=
  Keccak.SingleState.f1600_two_rounds_eq a

theorem times4_lanes_eq_spec (s : LaneState 4) (k : Fin 4) :
    sliceLane (times4Lanes s) k = Spec.Keccak.permute (sliceLane s k) :=
  Keccak.Parallel.times4_lanes_eq_spec s k

theorem times4_eq_spec (rounds : Nat) (states : Fin 4 → State)
    (hsz : ∀ k, (states k).size = 25) (k : Fin 4) :
    times4 rounds states k = specKeccakP rounds (states k) :=
  Keccak.Parallel.times4_eq_spec rounds states hsz k

theorem avx512_single_eq_spec (rounds : Nat) (state : State) (hsz : state.size = 25) :
    avx512Single rounds state = specKeccakP rounds state :=
  Keccak.Parallel.avx512_single_eq_spec rounds state hsz

theorem times8_lanes_eq_spec (s : LaneState 8) (k : Fin 8) :
    sliceLane (times8Lanes s) k = Spec.Keccak.permute (sliceLane s k) :=
  Keccak.Parallel.times8_lanes_eq_spec s k

theorem times8_eq_spec (rounds : Nat) (states : Fin 8 → State)
    (hsz : ∀ k, (states k).size = 25) (k : Fin 8) :
    times8 rounds states k = specKeccakP rounds (states k) :=
  Keccak.Parallel.times8_eq_spec rounds states hsz k

theorem first_block_eq_spec (N RATE OUT : Nat) (hOut : OUT ≤ 25)
    (block : Fin RATE → VecN N) (k : Fin N) (j : Fin OUT) :
    firstBlock N RATE OUT hOut block j k =
      (Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)))[j.val]! :=
  Keccak.FirstBlock.firstBlock_eq_spec N RATE OUT hOut block k j

theorem first_block_avx2_eq_spec (RATE OUT : Nat) (hOut : OUT ≤ 25)
    (block : Fin RATE → VecN 4) (k : Fin 4) (j : Fin OUT) :
    firstBlockAvx2 RATE OUT hOut block j k =
      (Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)))[j.val]! :=
  Keccak.FirstBlock.first_block_avx2_eq_spec RATE OUT hOut block k j

theorem first_block_avx512_eq_spec (RATE OUT : Nat) (hOut : OUT ≤ 25)
    (block : Fin RATE → VecN 8) (k : Fin 8) (j : Fin OUT) :
    firstBlockAvx512 RATE OUT hOut block j k =
      (Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)))[j.val]! :=
  Keccak.FirstBlock.first_block_avx512_eq_spec RATE OUT hOut block k j

end Keccak.Theorems
