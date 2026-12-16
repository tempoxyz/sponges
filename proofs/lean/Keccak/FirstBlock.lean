import Keccak.Parallel

/-!
# First-block sponge absorption refinement

Models the exact `first_block!` macro in `keccak/src/backends/x86.rs` (lines 22-57),
together with `times4::first_block_avx2` and `times8::first_block_avx512`:

1. Zero-pads the `RATE` input words into a 25-word state (equivalent to XORing
   into the all-zero initial sponge state `Array.replicate 25 0`).
2. Unrolls round 0 (`RC[0]`), followed by 11 pairs of rounds (`RC[1..23]`).
3. On round 23 (`RC[23]`):
   * If `OUT > 5`: runs a full `vecRound` and copies the first `OUT` words.
   * If `OUT ≤ 5`: computes only row 0 via the diagonal shortcut
     `b[x] = (a[6 * x] ^ d[x]).rotateLeft([0, 44, 43, 21, 14][x])`,
     applies chi on row 0, and XORs `RC[23]` into word 0.
-/

namespace Keccak.FirstBlock

open Spec.Keccak
open Keccak.SingleState
open Keccak.Parallel

/-- Diagonal rotation constants `[0, 44, 43, 21, 14]` from `backends/x86.rs` line 47. -/
def diagRot : Array Nat := #[0, 44, 43, 21, 14]

/-- Standard first-block sponge absorption: XOR `RATE` words into the zero initial state. -/
def absorbFirstBlock (RATE : Nat) (block : Fin RATE → Lane) : State :=
  Array.ofFn (n := 25) fun i =>
    if h : i.val < RATE then
      (Spec.Keccak.initial.1)[i.val]! ^^^ block ⟨i.val, h⟩
    else
      (Spec.Keccak.initial.1)[i.val]!

/-- Zero-pad `RATE` lane-sliced input words into a 25-word `LaneState N`. -/
def zeroPadRate (N RATE : Nat) (block : Fin RATE → VecN N) : LaneState N :=
  fun i => if h : i.val < RATE then block ⟨i.val, h⟩ else VecN.zero N

theorem sliceLane_zeroPadRate {N RATE : Nat} (block : Fin RATE → VecN N) (k : Fin N) :
    sliceLane (zeroPadRate N RATE block) k = absorbFirstBlock RATE (fun i => block i k) := by
  apply ext25 _ _ (sliceLane_size _ _) (by simp [absorbFirstBlock])
  intro i hi
  rw [sliceLane_at _ _ i hi]
  simp only [absorbFirstBlock]
  rw [ofFnAt _ i hi]
  have hinit : (Spec.Keccak.initial.1)[i]! = 0 := by
    simp [Spec.Keccak.initial, getElem!_pos, hi]
  by_cases h : i < RATE
  · simp [zeroPadRate, h, hinit, BitVec.zero_xor]
  · simp [zeroPadRate, h, hinit, VecN.zero]

/-- Row-0-only final round from `first_block!` lines 39-55 of `backends/x86.rs`. -/
def lastRoundRow0 (N : Nat) (a : LaneState N) (rcVal : Lane) : Fin 5 → VecN N :=
  let c : Fin 5 → VecN N := fun x =>
    VecN.xor (VecN.xor (VecN.xor (VecN.xor
      (a ⟨x.val, by omega⟩)
      (a ⟨x.val + 5, by omega⟩))
      (a ⟨x.val + 10, by omega⟩))
      (a ⟨x.val + 15, by omega⟩))
      (a ⟨x.val + 20, by omega⟩)
  let b : Fin 5 → VecN N := fun x =>
    let d := VecN.xor (c ⟨(x.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
                      (VecN.rotateLeft (c ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) 1)
    VecN.rotateLeft (VecN.xor (a ⟨6 * x.val, by omega⟩) d) diagRot[x.val]!
  fun x =>
    let chiVal := VecN.xor (b x)
      (VecN.and (VecN.not (b ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩))
                (b ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩))
    if x.val = 0 then VecN.xor chiVal (VecN.splat N rcVal) else chiVal

private theorem diag_rhoPi_eq (x : Fin 5) :
    ((x.val % 5 + 3 * (x.val / 5)) % 5 + 5 * (x.val % 5) = 6 * x.val) ∧
    ((6 * x.val) % 5 = x.val) ∧
    (Spec.Keccak.rotations[6 * x.val]! = diagRot[x.val]!) := by
  rcases x with ⟨x, hx⟩
  match x, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => dsimp; decide
  | _ + 5, h => omega

theorem lastRoundRow0_eq_spec {N : Nat} (a : LaneState N) (rcVal : Lane)
    (x : Fin 5) (k : Fin N) :
    lastRoundRow0 N a rcVal x k = (Spec.Keccak.round (sliceLane a k) rcVal)[x.val]! := by
  rw [roundAt (sliceLane a k) rcVal x.val (by omega)]
  let c : Fin 5 → VecN N := fun x' =>
    VecN.xor (VecN.xor (VecN.xor (VecN.xor
      (a ⟨x'.val, by omega⟩)
      (a ⟨x'.val + 5, by omega⟩))
      (a ⟨x'.val + 10, by omega⟩))
      (a ⟨x'.val + 15, by omega⟩))
      (a ⟨x'.val + 20, by omega⟩)
  let b : Fin 5 → VecN N := fun x' =>
    let d := VecN.xor (c ⟨(x'.val + 4) % 5, Nat.mod_lt _ (by decide)⟩)
                      (VecN.rotateLeft (c ⟨(x'.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) 1)
    VecN.rotateLeft (VecN.xor (a ⟨6 * x'.val, by omega⟩) d) diagRot[x'.val]!
  have hc : ∀ x' : Fin 5, c x' k = Spec.Keccak.parity (sliceLane a k) x'.val := by
    intro x'
    simp only [c, VecN.xor, Spec.Keccak.parity]
    rw [sliceLane_at a k x'.val (by omega),
        sliceLane_at a k (x'.val + 5) (by omega),
        sliceLane_at a k (x'.val + 10) (by omega),
        sliceLane_at a k (x'.val + 15) (by omega),
        sliceLane_at a k (x'.val + 20) (by omega)]
  have hb : ∀ x' : Fin 5, b x' k = Spec.Keccak.rhoPi (sliceLane a k) x'.val := by
    intro x'
    obtain ⟨hsrc, hmod, hrot⟩ := diag_rhoPi_eq x'
    simp only [b, VecN.rotateLeft, VecN.xor, hc]
    simp only [Spec.Keccak.rhoPi, hsrc, hrot, Spec.Keccak.theta, hmod, Spec.Keccak.delta]
    rw [sliceLane_at a k (6 * x'.val) (by omega)]
  have hdiv : x.val / 5 * 5 = 0 := by omega
  simp only [hdiv, Nat.zero_add]
  change (if x.val = 0 then
      VecN.xor (VecN.xor (b x)
        (VecN.and (VecN.not (b ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩))
                  (b ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩))) (VecN.splat N rcVal)
    else
      VecN.xor (b x)
        (VecN.and (VecN.not (b ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩))
                  (b ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩))) k = _
  by_cases hx0 : x.val = 0
  · simp only [hx0, ite_true, VecN.xor, VecN.and, VecN.not, VecN.splat]
    rw [hb x, hb ⟨(0 + 1) % 5, by decide⟩, hb ⟨(0 + 2) % 5, by decide⟩, hx0]
  · simp only [hx0, ite_false, VecN.xor, VecN.and, VecN.not]
    rw [hb x, hb ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩,
        hb ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩]

/-- Exact model of `first_block!` in `keccak/src/backends/x86.rs` (lines 22-57). -/
def firstBlock (N RATE OUT : Nat) (hOut : OUT ≤ 25) (block : Fin RATE → VecN N) :
    Fin OUT → VecN N :=
  let a0 := zeroPadRate N RATE block
  let a1 := vecRound N a0 Spec.Keccak.rc[0]!
  let midRcs := (Spec.Keccak.rc.toList.drop 1).take 22
  let a23 := twoRoundLoop (vecRound N) midRcs a1
  let rcLast := Spec.Keccak.rc[23]!
  if h : OUT > 5 then
    let a24 := vecRound N a23 rcLast
    fun j => a24 ⟨j.val, by omega⟩
  else
    let row0 := lastRoundRow0 N a23 rcLast
    fun j => row0 ⟨j.val, by omega⟩

private theorem rc_split :
    Spec.Keccak.rc.toList =
      [Spec.Keccak.rc[0]!] ++ ((Spec.Keccak.rc.toList.drop 1).take 22) ++ [Spec.Keccak.rc[23]!] := by
  decide

/-- General first-block sponge absorption equivalence theorem for any width `N`,
`RATE`, and `OUT ≤ 25` (covering both the `OUT > 5` full-round branch and the
`OUT ≤ 5` diagonal row-0 shortcut). -/
theorem firstBlock_eq_spec (N RATE OUT : Nat) (hOut : OUT ≤ 25)
    (block : Fin RATE → VecN N) (k : Fin N) (j : Fin OUT) :
    firstBlock N RATE OUT hOut block j k =
      (Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)))[j.val]! := by
  let a0 := zeroPadRate N RATE block
  let a1 := vecRound N a0 Spec.Keccak.rc[0]!
  let midRcs := (Spec.Keccak.rc.toList.drop 1).take 22
  let a23 := twoRoundLoop (vecRound N) midRcs a1
  have ha23 : sliceLane a23 k =
      ([Spec.Keccak.rc[0]!] ++ midRcs).foldl Spec.Keccak.round (sliceLane a0 k) := by
    simp only [a23, a1, List.singleton_append, List.foldl_cons]
    rw [twoRoundLoop_eq_foldl]
    have hfold : ∀ (l : List Lane) (s : LaneState N),
        sliceLane (l.foldl (vecRound N) s) k = l.foldl Spec.Keccak.round (sliceLane s k) := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons x xs ih => intro s; simp only [List.foldl_cons, ih, vecRound_lane_eq]
    rw [hfold, vecRound_lane_eq]
  have hperm : Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)) =
      Spec.Keccak.round (sliceLane a23 k) Spec.Keccak.rc[23]! := by
    rw [← sliceLane_zeroPadRate block k]
    unfold Spec.Keccak.permute
    rw [← Array.foldl_toList, rc_split, List.foldl_append, ha23]
    rfl
  rw [hperm]
  simp only [firstBlock]
  split
  · next hgt =>
    have h := congrArg (fun arr => arr[j.val]!) (vecRound_lane_eq a23 Spec.Keccak.rc[23]! k)
    rw [sliceLane_at _ _ j.val (by omega)] at h
    exact h
  · next hle =>
    exact lastRoundRow0_eq_spec a23 Spec.Keccak.rc[23]! ⟨j.val, by omega⟩ k

/-- AVX2 4-way specialization (`times4::first_block_avx2`). -/
def firstBlockAvx2 (RATE OUT : Nat) (hOut : OUT ≤ 25) (block : Fin RATE → VecN 4) :
    Fin OUT → VecN 4 :=
  firstBlock 4 RATE OUT hOut block

/-- AVX-512 8-way specialization (`times8::first_block_avx512`). -/
def firstBlockAvx512 (RATE OUT : Nat) (hOut : OUT ≤ 25) (block : Fin RATE → VecN 8) :
    Fin OUT → VecN 8 :=
  firstBlock 8 RATE OUT hOut block

theorem first_block_avx2_eq_spec (RATE OUT : Nat) (hOut : OUT ≤ 25)
    (block : Fin RATE → VecN 4) (k : Fin 4) (j : Fin OUT) :
    firstBlockAvx2 RATE OUT hOut block j k =
      (Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)))[j.val]! :=
  firstBlock_eq_spec 4 RATE OUT hOut block k j

theorem first_block_avx512_eq_spec (RATE OUT : Nat) (hOut : OUT ≤ 25)
    (block : Fin RATE → VecN 8) (k : Fin 8) (j : Fin OUT) :
    firstBlockAvx512 RATE OUT hOut block j k =
      (Spec.Keccak.permute (absorbFirstBlock RATE (fun i => block i k)))[j.val]! :=
  firstBlock_eq_spec 8 RATE OUT hOut block k j

end Keccak.FirstBlock
