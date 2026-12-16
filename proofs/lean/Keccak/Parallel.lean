import Keccak.SingleState

/-!
# Lane-sliced parallel Keccak-p[1600] refinement (`times4` AVX2 & `times8` AVX-512)

Models the exact straight-line round, 2-round-unrolled loop, 4x4 AVX2 transpose,
8x8 AVX-512 transpose, lane-sliced permutations, and single-state AVX-512VL wrapper
from `keccak/src/backends/x86/times4.rs` and `keccak/src/backends/x86/times8.rs`.
-/

namespace Keccak.Parallel

open Spec.Keccak
open Keccak.SingleState

/-- `N` parallel 64-bit lanes (models `__m256i` for `N = 4` and `__m512i` for `N = 8`). -/
abbrev VecN (N : Nat) := Fin N → Lane

/-- Lane-sliced 25-word Keccak state across `N` parallel instances. -/
abbrev LaneState (N : Nat) := Fin 25 → VecN N

namespace VecN

def zero (N : Nat) : VecN N := fun _ => 0
def splat (N : Nat) (x : Lane) : VecN N := fun _ => x
def xor {N : Nat} (a b : VecN N) : VecN N := fun k => a k ^^^ b k
def and {N : Nat} (a b : VecN N) : VecN N := fun k => a k &&& b k
def not {N : Nat} (a : VecN N) : VecN N := fun k => ~~~ (a k)
def rotateLeft {N : Nat} (a : VecN N) (n : Nat) : VecN N := fun k => (a k).rotateLeft n

end VecN

/-- Extract the `k`-th independent 25-word `Spec.Keccak.State` from a lane-sliced state. -/
def sliceLane {N : Nat} (s : LaneState N) (k : Fin N) : State :=
  Array.ofFn (n := 25) fun i => s i k

theorem sliceLane_size {N : Nat} (s : LaneState N) (k : Fin N) :
    (sliceLane s k).size = 25 := by
  simp [sliceLane]

theorem sliceLane_at {N : Nat} (s : LaneState N) (k : Fin N) (i : Nat) (hi : i < 25) :
    (sliceLane s k)[i]! = s ⟨i, hi⟩ k := by
  simp only [sliceLane]
  exact ofFnAt _ i hi

/-- Pack `N` independent states into a lane-sliced state. -/
def packLanes {N : Nat} (states : Fin N → State) : LaneState N :=
  fun i k => (states k)[i.val]!

theorem sliceLane_packLanes {N : Nat} (states : Fin N → State) (k : Fin N)
    (hsz : (states k).size = 25) :
    sliceLane (packLanes states) k = states k := by
  apply ext25 _ _ (sliceLane_size _ _) hsz
  intro i hi
  rw [sliceLane_at _ _ i hi]
  rfl

private theorem foldl_round_size (l : List Lane) (s : State) (hs : s.size = 25) :
    (l.foldl Spec.Keccak.round s).size = 25 := by
  induction l generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih _ (round_size _ _)

theorem specKeccakP_size (rounds : Nat) (s : State) (hs : s.size = 25) :
    (specKeccakP rounds s).size = 25 :=
  foldl_round_size _ s hs

/-- Inverse of `PI`: for each destination `dst ∈ 1..24`, the step index `I` with `PI[I] = dst`. -/
def piStepOfDst (dst : Nat) : Nat :=
  match dst with
  | 10 => 0  | 7  => 1  | 11 => 2  | 17 => 3  | 18 => 4  | 3  => 5
  | 5  => 6  | 16 => 7  | 8  => 8  | 21 => 9  | 24 => 10 | 4  => 11
  | 15 => 12 | 23 => 13 | 19 => 14 | 13 => 15 | 12 => 16 | 2  => 17
  | 20 => 18 | 14 => 19 | 22 => 20 | 9  => 21 | 6  => 22 | 1  => 23
  | _  => 0

/-- Straight-line parallel round matching `times4::round` and `times8::round`. -/
def vecRound (N : Nat) (a : LaneState N) (rcVal : Lane) : LaneState N :=
  let c : Fin 5 → VecN N := fun x =>
    VecN.xor (VecN.xor (VecN.xor (VecN.xor
      (a ⟨x.val, by omega⟩)
      (a ⟨x.val + 5, by omega⟩))
      (a ⟨x.val + 10, by omega⟩))
      (a ⟨x.val + 15, by omega⟩))
      (a ⟨x.val + 20, by omega⟩)
  let d : Fin 5 → VecN N := fun x =>
    VecN.xor (c ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
             (VecN.rotateLeft (c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) 1)
  let b : LaneState N := fun dst =>
    if dst.val = 0 then
      VecN.xor (a ⟨0, by decide⟩) (d ⟨0, by decide⟩)
    else
      let step := piStepOfDst dst.val
      let src := PI_SOURCE[step]!
      let rot := RHO[step]!
      VecN.rotateLeft (VecN.xor (a ⟨src % 25, Nat.mod_lt _ (by decide)⟩)
                                (d ⟨src % 5, Nat.mod_lt _ (by decide)⟩)) rot
  fun i =>
    let y := i.val / 5
    let x := i.val % 5
    let chiVal := VecN.xor (b ⟨5 * y + x, by omega⟩)
      (VecN.and (VecN.not (b ⟨5 * y + (x + 1) % 5, by omega⟩))
                (b ⟨5 * y + (x + 2) % 5, by omega⟩))
    if i.val = 0 then VecN.xor chiVal (VecN.splat N rcVal) else chiVal

/-- 2-round-unrolled parallel permutation matching `times4::permute` and `times8::p1600_avx512_lanes`. -/
def vecPermute (N : Nat) (rounds : Nat) (a : LaneState N) : LaneState N :=
  twoRoundLoop (vecRound N) (Spec.Keccak.rc.toList.drop (24 - rounds)) a

private theorem piStep_spec (dst : Fin 25) (h : dst.val ≠ 0) :
    let step := piStepOfDst dst.val
    let src := PI_SOURCE[step]!
    let rot := RHO[step]!
    PI[step]! = dst.val ∧
    src < 25 ∧
    (dst.val % 5 + 3 * (dst.val / 5)) % 5 + 5 * (dst.val % 5) = src ∧
    Spec.Keccak.rotations[src]! = rot := by
  rcases dst with ⟨d, hd⟩
  match d, hd with
  | 0, _ => exact absurd rfl h
  | 1, _ | 2, _ | 3, _ | 4, _
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => dsimp; decide
  | _ + 25, h => omega

theorem vecRound_lane_eq {N : Nat} (a : LaneState N) (rcVal : Lane) (k : Fin N) :
    sliceLane (vecRound N a rcVal) k = Spec.Keccak.round (sliceLane a k) rcVal := by
  apply ext25 _ _ (sliceLane_size _ _) (round_size _ _)
  intro i hi
  rw [sliceLane_at _ _ i hi, roundAt _ _ i hi]
  let c : Fin 5 → VecN N := fun x =>
    VecN.xor (VecN.xor (VecN.xor (VecN.xor
      (a ⟨x.val, by omega⟩)
      (a ⟨x.val + 5, by omega⟩))
      (a ⟨x.val + 10, by omega⟩))
      (a ⟨x.val + 15, by omega⟩))
      (a ⟨x.val + 20, by omega⟩)
  let d : Fin 5 → VecN N := fun x =>
    VecN.xor (c ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
             (VecN.rotateLeft (c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) 1)
  let b : LaneState N := fun dst =>
    if dst.val = 0 then
      VecN.xor (a ⟨0, by decide⟩) (d ⟨0, by decide⟩)
    else
      let step := piStepOfDst dst.val
      let src := PI_SOURCE[step]!
      let rot := RHO[step]!
      VecN.rotateLeft (VecN.xor (a ⟨src % 25, Nat.mod_lt _ (by decide)⟩)
                                (d ⟨src % 5, Nat.mod_lt _ (by decide)⟩)) rot
  have hc : ∀ x : Fin 5, c x k = Spec.Keccak.parity (sliceLane a k) x.val := by
    intro x
    simp only [c, VecN.xor, Spec.Keccak.parity]
    rw [sliceLane_at a k x.val (by omega),
        sliceLane_at a k (x.val + 5) (by omega),
        sliceLane_at a k (x.val + 10) (by omega),
        sliceLane_at a k (x.val + 15) (by omega),
        sliceLane_at a k (x.val + 20) (by omega)]
  have hd : ∀ x : Fin 5, d x k = Spec.Keccak.delta (sliceLane a k) x.val := by
    intro x
    simp only [d, VecN.xor, VecN.rotateLeft, Spec.Keccak.delta, hc]
  have hb : ∀ dst : Fin 25, b dst k = Spec.Keccak.rhoPi (sliceLane a k) dst.val := by
    intro dst
    by_cases h0 : dst.val = 0
    · have hdst : dst = ⟨0, by decide⟩ := Fin.ext h0
      subst hdst
      simp only [b, ite_true, VecN.xor, hd]
      have hrot0 : Spec.Keccak.rotations[0]! = 0 := rfl
      simp only [Spec.Keccak.rhoPi, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.add_zero,
        hrot0, Spec.Keccak.theta]
      rw [sliceLane_at a k 0 (by decide), ProofCommon.KeccakLaneGeneric.rotateLeft_zero]
    · obtain ⟨_, hsrc_lt, hsrc_eq, hrot_eq⟩ := piStep_spec dst h0
      simp only [b, h0, ite_false, VecN.rotateLeft, VecN.xor, hd]
      simp only [Spec.Keccak.rhoPi, hsrc_eq, hrot_eq, Spec.Keccak.theta]
      rw [sliceLane_at a k _ hsrc_lt]
      have hfin : (⟨PI_SOURCE[piStepOfDst dst.val]! % 25, Nat.mod_lt _ (by decide)⟩ : Fin 25) =
          ⟨PI_SOURCE[piStepOfDst dst.val]!, hsrc_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hsrc_lt)
      rw [hfin]
  have h5y : 5 * (i / 5) + i % 5 = i := by omega
  have h5y1 : 5 * (i / 5) + (i % 5 + 1) % 5 = i / 5 * 5 + (i + 1) % 5 := by omega
  have h5y2 : 5 * (i / 5) + (i % 5 + 2) % 5 = i / 5 * 5 + (i + 2) % 5 := by omega
  by_cases hi0 : i = 0
  · change (if i = 0 then
        VecN.xor (VecN.xor (b ⟨5 * (i / 5) + i % 5, by omega⟩)
          (VecN.and (VecN.not (b ⟨5 * (i / 5) + (i % 5 + 1) % 5, by omega⟩))
                    (b ⟨5 * (i / 5) + (i % 5 + 2) % 5, by omega⟩))) (VecN.splat N rcVal)
      else
        VecN.xor (b ⟨5 * (i / 5) + i % 5, by omega⟩)
          (VecN.and (VecN.not (b ⟨5 * (i / 5) + (i % 5 + 1) % 5, by omega⟩))
                    (b ⟨5 * (i / 5) + (i % 5 + 2) % 5, by omega⟩))) k = _
    simp only [hi0, ite_true, VecN.xor, VecN.and, VecN.not, VecN.splat]
    rw [hb ⟨5 * (0 / 5) + 0 % 5, by omega⟩,
        hb ⟨5 * (0 / 5) + (0 % 5 + 1) % 5, by omega⟩,
        hb ⟨5 * (0 / 5) + (0 % 5 + 2) % 5, by omega⟩]
  · change (if i = 0 then
        VecN.xor (VecN.xor (b ⟨5 * (i / 5) + i % 5, by omega⟩)
          (VecN.and (VecN.not (b ⟨5 * (i / 5) + (i % 5 + 1) % 5, by omega⟩))
                    (b ⟨5 * (i / 5) + (i % 5 + 2) % 5, by omega⟩))) (VecN.splat N rcVal)
      else
        VecN.xor (b ⟨5 * (i / 5) + i % 5, by omega⟩)
          (VecN.and (VecN.not (b ⟨5 * (i / 5) + (i % 5 + 1) % 5, by omega⟩))
                    (b ⟨5 * (i / 5) + (i % 5 + 2) % 5, by omega⟩))) k = _
    simp only [hi0, ite_false, VecN.xor, VecN.and, VecN.not]
    rw [hb ⟨5 * (i / 5) + i % 5, by omega⟩,
        hb ⟨5 * (i / 5) + (i % 5 + 1) % 5, by omega⟩,
        hb ⟨5 * (i / 5) + (i % 5 + 2) % 5, by omega⟩]
    simp only [h5y, h5y1, h5y2]

private theorem foldl_vecRound_lane_eq {N : Nat} (l : List Lane) (s : LaneState N) (k : Fin N) :
    sliceLane (l.foldl (vecRound N) s) k = l.foldl Spec.Keccak.round (sliceLane s k) := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, vecRound_lane_eq]

theorem vecPermute_lane_eq {N : Nat} (rounds : Nat) (a : LaneState N) (k : Fin N) :
    sliceLane (vecPermute N rounds a) k = specKeccakP rounds (sliceLane a k) := by
  unfold vecPermute specKeccakP
  rw [twoRoundLoop_eq_foldl]
  exact foldl_vecRound_lane_eq _ a k

/-! ## AVX2 4-way (`times4`) & 4x4 transpose -/

/-- Models `_mm256_unpacklo_epi64`. -/
def unpacklo4 (a b : VecN 4) : VecN 4
  | ⟨0, _⟩ => a ⟨0, by decide⟩
  | ⟨1, _⟩ => b ⟨0, by decide⟩
  | ⟨2, _⟩ => a ⟨2, by decide⟩
  | ⟨3, _⟩ => b ⟨2, by decide⟩

/-- Models `_mm256_unpackhi_epi64`. -/
def unpackhi4 (a b : VecN 4) : VecN 4
  | ⟨0, _⟩ => a ⟨1, by decide⟩
  | ⟨1, _⟩ => b ⟨1, by decide⟩
  | ⟨2, _⟩ => a ⟨3, by decide⟩
  | ⟨3, _⟩ => b ⟨3, by decide⟩

/-- Models `_mm256_permute2x128_si256::<0x20>` (low 128-bit halves of `a` and `b`). -/
def permute2x128_20 (a b : VecN 4) : VecN 4
  | ⟨0, _⟩ => a ⟨0, by decide⟩
  | ⟨1, _⟩ => a ⟨1, by decide⟩
  | ⟨2, _⟩ => b ⟨0, by decide⟩
  | ⟨3, _⟩ => b ⟨1, by decide⟩

/-- Models `_mm256_permute2x128_si256::<0x31>` (high 128-bit halves of `a` and `b`). -/
def permute2x128_31 (a b : VecN 4) : VecN 4
  | ⟨0, _⟩ => a ⟨2, by decide⟩
  | ⟨1, _⟩ => a ⟨3, by decide⟩
  | ⟨2, _⟩ => b ⟨2, by decide⟩
  | ⟨3, _⟩ => b ⟨3, by decide⟩

/-- Exact model of `times4::transpose` (lines 162-177 of `times4.rs`). -/
def transpose4 (rows : Fin 4 → VecN 4) : Fin 4 → VecN 4 :=
  let r0 := rows ⟨0, by decide⟩
  let r1 := rows ⟨1, by decide⟩
  let r2 := rows ⟨2, by decide⟩
  let r3 := rows ⟨3, by decide⟩
  let t0 := unpacklo4 r0 r1
  let t1 := unpackhi4 r0 r1
  let t2 := unpacklo4 r2 r3
  let t3 := unpackhi4 r2 r3
  fun
  | ⟨0, _⟩ => permute2x128_20 t0 t2
  | ⟨1, _⟩ => permute2x128_20 t1 t3
  | ⟨2, _⟩ => permute2x128_31 t0 t2
  | ⟨3, _⟩ => permute2x128_31 t1 t3

theorem transpose4_spec (rows : Fin 4 → VecN 4) (j k : Fin 4) :
    transpose4 rows j k = rows k j := by
  rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  match j, hj, k, hk with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
  | _ + 4, h, _, _ => omega
  | _, _, _ + 4, h => omega

/-- Exact model of `times4::p1600_avx2_lanes::<24>`. -/
def times4Lanes (s : LaneState 4) : LaneState 4 :=
  vecPermute 4 24 s

/-- Exact model of `times4::p1600_avx2::<ROUNDS>` (transpose in, permute, transpose out). -/
def times4 (rounds : Nat) (states : Fin 4 → State) : Fin 4 → State :=
  let lanesIn : LaneState 4 := fun i =>
    if h24 : i.val < 24 then
      let blk := (i.val / 4) * 4
      let rows : Fin 4 → VecN 4 := fun k j => (states k)[blk + j.val]!
      transpose4 rows ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    else
      fun k => (states k)[24]!
  let lanesOut := vecPermute 4 rounds lanesIn
  fun k => Array.ofFn (n := 25) fun i =>
    if h24 : i.val < 24 then
      let blk := (i.val / 4) * 4
      let cols : Fin 4 → VecN 4 := fun j => lanesOut ⟨blk + j.val, by omega⟩
      transpose4 cols k ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    else
      lanesOut ⟨24, by decide⟩ k

theorem times4_lanes_eq_spec (s : LaneState 4) (k : Fin 4) :
    sliceLane (times4Lanes s) k = Spec.Keccak.permute (sliceLane s k) := by
  rw [times4Lanes, vecPermute_lane_eq, specKeccakP_24]

theorem times4_eq_spec (rounds : Nat) (states : Fin 4 → State)
    (hsz : ∀ k, (states k).size = 25) (k : Fin 4) :
    times4 rounds states k = specKeccakP rounds (states k) := by
  let lanesIn : LaneState 4 := fun i =>
    if h24 : i.val < 24 then
      let blk := (i.val / 4) * 4
      let rows : Fin 4 → VecN 4 := fun k' j => (states k')[blk + j.val]!
      transpose4 rows ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    else
      fun k' => (states k')[24]!
  have hin : ∀ m : Fin 4, sliceLane lanesIn m = states m := by
    intro m
    apply ext25 _ _ (sliceLane_size _ _) (hsz m)
    intro i hi
    rw [sliceLane_at _ _ i hi]
    by_cases h24 : i < 24
    · simp only [lanesIn, h24, dite_true, transpose4_spec]
      have : i / 4 * 4 + i % 4 = i := by omega
      rw [this]
    · have hi24 : i = 24 := by omega
      subst hi24
      simp only [lanesIn]
      rfl
  apply ext25 _ _ (by simp [times4]) (specKeccakP_size rounds (states k) (hsz k))
  intro i hi
  simp only [times4]
  rw [ofFnAt _ i hi]
  have hperm := vecPermute_lane_eq rounds lanesIn k
  rw [hin k] at hperm
  by_cases h24 : i < 24
  · simp only [h24, dite_true, transpose4_spec]
    have hidx : (⟨i / 4 * 4 + i % 4, by omega⟩ : Fin 25) = ⟨i, hi⟩ :=
      Fin.ext (show i / 4 * 4 + i % 4 = i by omega)
    rw [hidx]
    have h := congrArg (fun arr => arr[i]!) hperm
    rw [sliceLane_at _ _ i hi] at h
    exact h
  · have hi24 : i = 24 := by omega
    subst hi24
    simp only [Nat.lt_irrefl, dite_false]
    have h := congrArg (fun arr => arr[24]!) hperm
    rw [sliceLane_at _ _ 24 (by decide)] at h
    exact h

/-- Exact model of `times4::p1600_avx512_single::<ROUNDS>` (lines 241-250 of `times4.rs`). -/
def avx512Single (rounds : Nat) (state : State) : State :=
  let lanesIn : LaneState 4 := fun i k =>
    if k.val = 0 then state[i.val]! else 0
  let lanesOut := vecPermute 4 rounds lanesIn
  sliceLane lanesOut ⟨0, by decide⟩

theorem avx512_single_eq_spec (rounds : Nat) (state : State) (hsz : state.size = 25) :
    avx512Single rounds state = specKeccakP rounds state := by
  unfold avx512Single
  rw [vecPermute_lane_eq]
  apply congrArg (specKeccakP rounds)
  apply ext25 _ _ (sliceLane_size _ _) hsz
  intro i hi
  rw [sliceLane_at _ _ i hi]
  rfl

/-! ## AVX-512F 8-way (`times8`) & 8x8 transpose -/

/-- Models `_mm512_unpacklo_epi64`. -/
def unpacklo8 (a b : VecN 8) : VecN 8
  | ⟨0, _⟩ => a ⟨0, by decide⟩ | ⟨1, _⟩ => b ⟨0, by decide⟩
  | ⟨2, _⟩ => a ⟨2, by decide⟩ | ⟨3, _⟩ => b ⟨2, by decide⟩
  | ⟨4, _⟩ => a ⟨4, by decide⟩ | ⟨5, _⟩ => b ⟨4, by decide⟩
  | ⟨6, _⟩ => a ⟨6, by decide⟩ | ⟨7, _⟩ => b ⟨6, by decide⟩

/-- Models `_mm512_unpackhi_epi64`. -/
def unpackhi8 (a b : VecN 8) : VecN 8
  | ⟨0, _⟩ => a ⟨1, by decide⟩ | ⟨1, _⟩ => b ⟨1, by decide⟩
  | ⟨2, _⟩ => a ⟨3, by decide⟩ | ⟨3, _⟩ => b ⟨3, by decide⟩
  | ⟨4, _⟩ => a ⟨5, by decide⟩ | ⟨5, _⟩ => b ⟨5, by decide⟩
  | ⟨6, _⟩ => a ⟨7, by decide⟩ | ⟨7, _⟩ => b ⟨7, by decide⟩

/-- Models `_mm512_shuffle_i64x2::<0x88>` (128-bit lanes 0,2 of `a` and 0,2 of `b`). -/
def shuffle_i64x2_88 (a b : VecN 8) : VecN 8
  | ⟨0, _⟩ => a ⟨0, by decide⟩ | ⟨1, _⟩ => a ⟨1, by decide⟩
  | ⟨2, _⟩ => a ⟨4, by decide⟩ | ⟨3, _⟩ => a ⟨5, by decide⟩
  | ⟨4, _⟩ => b ⟨0, by decide⟩ | ⟨5, _⟩ => b ⟨1, by decide⟩
  | ⟨6, _⟩ => b ⟨4, by decide⟩ | ⟨7, _⟩ => b ⟨5, by decide⟩

/-- Models `_mm512_shuffle_i64x2::<0xdd>` (128-bit lanes 1,3 of `a` and 1,3 of `b`). -/
def shuffle_i64x2_dd (a b : VecN 8) : VecN 8
  | ⟨0, _⟩ => a ⟨2, by decide⟩ | ⟨1, _⟩ => a ⟨3, by decide⟩
  | ⟨2, _⟩ => a ⟨6, by decide⟩ | ⟨3, _⟩ => a ⟨7, by decide⟩
  | ⟨4, _⟩ => b ⟨2, by decide⟩ | ⟨5, _⟩ => b ⟨3, by decide⟩
  | ⟨6, _⟩ => b ⟨6, by decide⟩ | ⟨7, _⟩ => b ⟨7, by decide⟩

/-- Exact model of `times8::transpose` (lines 155-184 of `times8.rs`). -/
def transpose8 (r : Fin 8 → VecN 8) : Fin 8 → VecN 8 :=
  let lo0 := unpacklo8 (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  let lo1 := unpacklo8 (r ⟨2, by decide⟩) (r ⟨3, by decide⟩)
  let lo2 := unpacklo8 (r ⟨4, by decide⟩) (r ⟨5, by decide⟩)
  let lo3 := unpacklo8 (r ⟨6, by decide⟩) (r ⟨7, by decide⟩)
  let hi0 := unpackhi8 (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  let hi1 := unpackhi8 (r ⟨2, by decide⟩) (r ⟨3, by decide⟩)
  let hi2 := unpackhi8 (r ⟨4, by decide⟩) (r ⟨5, by decide⟩)
  let hi3 := unpackhi8 (r ⟨6, by decide⟩) (r ⟨7, by decide⟩)
  fun
  | ⟨0, _⟩ => shuffle_i64x2_88 (shuffle_i64x2_88 lo0 lo1) (shuffle_i64x2_88 lo2 lo3)
  | ⟨1, _⟩ => shuffle_i64x2_88 (shuffle_i64x2_88 hi0 hi1) (shuffle_i64x2_88 hi2 hi3)
  | ⟨2, _⟩ => shuffle_i64x2_88 (shuffle_i64x2_dd lo0 lo1) (shuffle_i64x2_dd lo2 lo3)
  | ⟨3, _⟩ => shuffle_i64x2_88 (shuffle_i64x2_dd hi0 hi1) (shuffle_i64x2_dd hi2 hi3)
  | ⟨4, _⟩ => shuffle_i64x2_dd (shuffle_i64x2_88 lo0 lo1) (shuffle_i64x2_88 lo2 lo3)
  | ⟨5, _⟩ => shuffle_i64x2_dd (shuffle_i64x2_88 hi0 hi1) (shuffle_i64x2_88 hi2 hi3)
  | ⟨6, _⟩ => shuffle_i64x2_dd (shuffle_i64x2_dd lo0 lo1) (shuffle_i64x2_dd lo2 lo3)
  | ⟨7, _⟩ => shuffle_i64x2_dd (shuffle_i64x2_dd hi0 hi1) (shuffle_i64x2_dd hi2 hi3)

theorem transpose8_spec (r : Fin 8 → VecN 8) (j k : Fin 8) :
    transpose8 r j k = r k j := by
  rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  match j, hj, k, hk with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _ | 5, _, 7, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ | 6, _, 7, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ | 7, _, 7, _ => rfl
  | _ + 8, h, _, _ => omega
  | _, _, _ + 8, h => omega

/-- Exact model of `times8::p1600_avx512_lanes::<24>`. -/
def times8Lanes (s : LaneState 8) : LaneState 8 :=
  vecPermute 8 24 s

/-- Exact model of `times8::p1600_avx512::<ROUNDS>` (transpose in, permute, transpose out). -/
def times8 (rounds : Nat) (states : Fin 8 → State) : Fin 8 → State :=
  let lanesIn : LaneState 8 := fun i =>
    if h24 : i.val < 24 then
      let blk := (i.val / 8) * 8
      let rows : Fin 8 → VecN 8 := fun k j => (states k)[blk + j.val]!
      transpose8 rows ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    else
      fun k => (states k)[24]!
  let lanesOut := vecPermute 8 rounds lanesIn
  fun k => Array.ofFn (n := 25) fun i =>
    if h24 : i.val < 24 then
      let blk := (i.val / 8) * 8
      let cols : Fin 8 → VecN 8 := fun j => lanesOut ⟨blk + j.val, by omega⟩
      transpose8 cols k ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    else
      lanesOut ⟨24, by decide⟩ k

theorem times8_lanes_eq_spec (s : LaneState 8) (k : Fin 8) :
    sliceLane (times8Lanes s) k = Spec.Keccak.permute (sliceLane s k) := by
  rw [times8Lanes, vecPermute_lane_eq, specKeccakP_24]

theorem times8_eq_spec (rounds : Nat) (states : Fin 8 → State)
    (hsz : ∀ k, (states k).size = 25) (k : Fin 8) :
    times8 rounds states k = specKeccakP rounds (states k) := by
  let lanesIn : LaneState 8 := fun i =>
    if h24 : i.val < 24 then
      let blk := (i.val / 8) * 8
      let rows : Fin 8 → VecN 8 := fun k' j => (states k')[blk + j.val]!
      transpose8 rows ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    else
      fun k' => (states k')[24]!
  have hin : ∀ m : Fin 8, sliceLane lanesIn m = states m := by
    intro m
    apply ext25 _ _ (sliceLane_size _ _) (hsz m)
    intro i hi
    rw [sliceLane_at _ _ i hi]
    by_cases h24 : i < 24
    · simp only [lanesIn, h24, dite_true, transpose8_spec]
      have : i / 8 * 8 + i % 8 = i := by omega
      rw [this]
    · have hi24 : i = 24 := by omega
      subst hi24
      simp only [lanesIn]
      rfl
  apply ext25 _ _ (by simp [times8]) (specKeccakP_size rounds (states k) (hsz k))
  intro i hi
  simp only [times8]
  rw [ofFnAt _ i hi]
  have hperm := vecPermute_lane_eq rounds lanesIn k
  rw [hin k] at hperm
  by_cases h24 : i < 24
  · simp only [h24, dite_true, transpose8_spec]
    have hidx : (⟨i / 8 * 8 + i % 8, by omega⟩ : Fin 25) = ⟨i, hi⟩ :=
      Fin.ext (show i / 8 * 8 + i % 8 = i by omega)
    rw [hidx]
    have h := congrArg (fun arr => arr[i]!) hperm
    rw [sliceLane_at _ _ i hi] at h
    exact h
  · have hi24 : i = 24 := by omega
    subst hi24
    simp only [Nat.lt_irrefl, dite_false]
    have h := congrArg (fun arr => arr[24]!) hperm
    rw [sliceLane_at _ _ 24 (by decide)] at h
    exact h

end Keccak.Parallel
