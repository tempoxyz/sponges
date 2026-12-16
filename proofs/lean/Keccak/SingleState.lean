import Spec.ShakeWords
import ProofCommon.KeccakLaneGeneric

/-!
# Single-state Keccak-f[1600] & 2-round-unrolled loop refinement

Models:
* `keccak/src/consts.rs` (`RHO`, `PI`, `RC`)
* `keccak/src/backends/soft.rs` (`keccak_p_inline::<u64, ROUNDS>`)
* 2-round-unrolled permutation loop used in `backends/x86/times4.rs` and `times8.rs`

Proves exact equivalence to `Spec.Keccak.round` and `Spec.Keccak.permute`.
-/

namespace Keccak.SingleState

open Spec.Keccak

/-- Rotation offsets from `keccak/src/consts.rs` (`RHO`). -/
def RHO : Array Nat := #[
  1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
]

/-- Destination lane indices from `keccak/src/consts.rs` (`PI`). -/
def PI : Array Nat := #[
  10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
]

/-- Source lane indices from `times4.rs` / `times8.rs` (`PI_SOURCE`). -/
def PI_SOURCE : Array Nat := #[
  1, 10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6
]

/-- Round constants from `keccak/src/consts.rs` (`RC`). -/
abbrev RC : Array Lane := Spec.Keccak.rc

/-- Parameterized Keccak-p[1600, rounds] specification (last `rounds` rounds of Keccak-f[1600]). -/
def specKeccakP (rounds : Nat) (a : State) : State :=
  (Spec.Keccak.rc.toList.drop (24 - rounds)).foldl Spec.Keccak.round a

theorem specKeccakP_24 (a : State) : specKeccakP 24 a = Spec.Keccak.permute a := by
  simp [specKeccakP, Spec.Keccak.permute, Array.foldl_toList]

/-- Theta step of `soft::keccak_p_inline`. -/
def softTheta (a : State) : State :=
  let c : Array Lane := Array.ofFn (n := 5) fun x =>
    a[x.val]! ^^^ a[5 + x.val]! ^^^ a[10 + x.val]! ^^^ a[15 + x.val]! ^^^ a[20 + x.val]!
  Array.ofFn (n := 25) fun i =>
    let x := i.val % 5
    let d := c[(x + 4) % 5]! ^^^ (c[(x + 1) % 5]!).rotateLeft 1
    a[i.val]! ^^^ d

/-- Loop-carried Rho+Pi step of `soft::keccak_p_inline` (lines 93-98 of `soft.rs`),
parameterized by an abstract rotation operator for fast kernel reduction. -/
def softRhoPiLoopGen {α : Type} (rot : α → Nat → α) (st : Fin 25 → α) (last : α) :
    Nat → (Fin 25 → α)
  | 0 => st
  | k + 1 =>
    let idx := 23 - k
    let dst := PI[idx]!
    let saved := st ⟨dst % 25, Nat.mod_lt _ (by decide)⟩
    let st' := fun j : Fin 25 =>
      if j.val = dst then rot last RHO[idx]! else st j
    softRhoPiLoopGen rot st' saved k

def softRhoPiLoop (st : Fin 25 → Lane) (last : Lane) (n : Nat) : Fin 25 → Lane :=
  softRhoPiLoopGen BitVec.rotateLeft st last n

def softRhoPi (a : State) : State :=
  let st := softTheta a
  let f := softRhoPiLoop (fun j => st[j.val]!) st[1]! 24
  Array.ofFn (n := 25) f

/-- Chi + Iota step of `soft::keccak_p_inline` (lines 101-114 of `soft.rs`). -/
def softChiIota (b : State) (rcVal : Lane) : State :=
  let out := Array.ofFn (n := 25) fun i =>
    let y := (i.val / 5) * 5
    let x := i.val % 5
    let t1 := ~~~ b[y + (x + 1) % 5]!
    let t2 := b[y + (x + 2) % 5]!
    b[y + x]! ^^^ (t1 &&& t2)
  out.setIfInBounds 0 (out[0]! ^^^ rcVal)

/-- One round of `soft::keccak_p_inline`. -/
def softRound (a : State) (rcVal : Lane) : State :=
  softChiIota (softRhoPi a) rcVal

/-- `soft::keccak_p_inline::<u64, ROUNDS>`. -/
def softKeccakP (rounds : Nat) (a : State) : State :=
  (RC.toList.drop (24 - rounds)).foldl softRound a

/-- `soft::keccak_p::<u64, 24>` (Keccak-f[1600]). -/
def softF1600 (a : State) : State :=
  softKeccakP 24 a

private theorem softTheta_at (a : State) (i : Nat) (hi : i < 25) :
    (softTheta a)[i]! = Spec.Keccak.theta a i := by
  simp only [softTheta]
  rw [ofFnAt _ i hi]
  have h1 : (i % 5 + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h2 : (i % 5 + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hc : ∀ x (hx : x < 5),
      (Array.ofFn (n := 5) fun k =>
        a[k.val]! ^^^ a[5 + k.val]! ^^^ a[10 + k.val]! ^^^ a[15 + k.val]! ^^^ a[20 + k.val]!)[x]! =
      Spec.Keccak.parity a x := by
    intro x hx
    rw [getElem!_pos _ x (by simpa using hx), Array.getElem_ofFn]
    simp only [Spec.Keccak.parity, Nat.add_comm]
  rw [hc _ h1, hc _ h2]
  rfl

private theorem softRhoPiLoopGen_at {α : Type} (rot : α → Nat → α) (st : Fin 25 → α) (j : Fin 25) :
    softRhoPiLoopGen rot st (st ⟨1, by decide⟩) 24 j =
      if j.val = 0 then st ⟨0, by decide⟩
      else
        let x := j.val % 5
        let y := j.val / 5
        let src := (x + 3 * y) % 5 + 5 * x
        rot (st ⟨src, by omega⟩) Spec.Keccak.rotations[src]! := by
  rcases j with ⟨j, hj⟩
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _
  | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    dsimp only [Spec.Keccak.rotations]
    rfl
  | _ + 25, h => omega

private theorem softRhoPiLoop_at (st : Fin 25 → Lane) (j : Fin 25) :
    softRhoPiLoop st (st ⟨1, by decide⟩) 24 j =
      let x := j.val % 5
      let y := j.val / 5
      let src := (x + 3 * y) % 5 + 5 * x
      (st ⟨src, by omega⟩).rotateLeft Spec.Keccak.rotations[src]! := by
  unfold softRhoPiLoop
  rw [softRhoPiLoopGen_at]
  by_cases h0 : j.val = 0
  · simp only [h0, ite_true, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.add_zero]
    exact (ProofCommon.KeccakLaneGeneric.rotateLeft_zero _).symm
  · simp only [h0, ite_false]

private theorem softRhoPi_at (a : State) (i : Nat) (hi : i < 25) :
    (softRhoPi a)[i]! = Spec.Keccak.rhoPi a i := by
  simp only [softRhoPi]
  rw [ofFnAt _ i hi]
  have h1 : (softTheta a)[1]! = (fun j : Fin 25 => (softTheta a)[j.val]!) ⟨1, by decide⟩ := rfl
  rw [h1, softRhoPiLoop_at]
  simp only [Spec.Keccak.rhoPi]
  rw [softTheta_at a _ (by omega)]

theorem softRound_size (a : State) (rcVal : Lane) : (softRound a rcVal).size = 25 := by
  simp [softRound, softChiIota]

theorem softRound_eq_spec (a : State) (rcVal : Lane) :
    softRound a rcVal = Spec.Keccak.round a rcVal := by
  apply ext25 _ _ (softRound_size a rcVal) (round_size a rcVal)
  intro i hi
  rw [roundAt a rcVal i hi]
  simp only [softRound, softChiIota]
  have hmod1 : (i % 5 + 1) % 5 = (i + 1) % 5 := by omega
  have hmod2 : (i % 5 + 2) % 5 = (i + 2) % 5 := by omega
  have hdivmod : i / 5 * 5 + i % 5 = i := by omega
  by_cases h0 : i = 0
  · subst h0
    rw [getElem!_pos _ 0 (by simp), Array.getElem_setIfInBounds (by simp)]
    simp only [ite_true]
    rw [ofFnAt _ 0 (by decide)]
    simp only [Nat.zero_div, Nat.zero_mul, Nat.zero_add, Nat.zero_mod]
    rw [softRhoPi_at a 0 (by decide), softRhoPi_at a 1 (by decide), softRhoPi_at a 2 (by decide)]
  · rw [getElem!_pos _ i (by simp [hi]), Array.getElem_setIfInBounds (by simp [hi])]
    simp only [Ne.symm h0, ite_false, h0]
    rw [Array.getElem_ofFn]
    simp only [hmod1, hmod2, hdivmod]
    rw [softRhoPi_at a i hi,
        softRhoPi_at a (i / 5 * 5 + (i + 1) % 5) (by omega),
        softRhoPi_at a (i / 5 * 5 + (i + 2) % 5) (by omega)]

private theorem foldl_eq_of_fn_eq {α β : Type} {f g : β → α → β} (hfg : ∀ b a, f b a = g b a)
    (l : List α) (s : β) : l.foldl f s = l.foldl g s := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hfg]
    exact ih _

theorem softKeccakP_eq_spec_aux (l : List Lane) (s : State) :
    l.foldl softRound s = l.foldl Spec.Keccak.round s :=
  foldl_eq_of_fn_eq softRound_eq_spec l s

theorem softKeccakP_eq_spec (rounds : Nat) (a : State) :
    softKeccakP rounds a = specKeccakP rounds a :=
  softKeccakP_eq_spec_aux _ a

theorem softF1600_eq_spec (a : State) :
    softF1600 a = Spec.Keccak.permute a := by
  rw [softF1600, softKeccakP_eq_spec, specKeccakP_24]

/-! ## 2-round-unrolled permutation loop equivalence -/

/-- 2-round-unrolled loop modeling `as_chunks::<2>()` in `times4.rs` and `times8.rs`. -/
def twoRoundLoop {α : Type} (step : α → Lane → α) : List Lane → α → α
  | [], s => s
  | [rc0], s => step s rc0
  | rc0 :: rc1 :: rest, s => twoRoundLoop step rest (step (step s rc0) rc1)

theorem twoRoundLoop_eq_foldl {α : Type} (step : α → Lane → α) (rcs : List Lane) (s : α) :
    twoRoundLoop step rcs s = rcs.foldl step s := by
  match rcs with
  | [] => rfl
  | [rc0] => rfl
  | rc0 :: rc1 :: rest =>
    rw [twoRoundLoop, List.foldl_cons, List.foldl_cons]
    exact twoRoundLoop_eq_foldl step rest (step (step s rc0) rc1)

/-- 2-round-unrolled Keccak-p[1600, rounds]. -/
def p1600TwoRounds (rounds : Nat) (a : State) : State :=
  twoRoundLoop Spec.Keccak.round (Spec.Keccak.rc.toList.drop (24 - rounds)) a

/-- 2-round-unrolled Keccak-f[1600]. -/
def f1600TwoRounds (a : State) : State :=
  twoRoundLoop Spec.Keccak.round Spec.Keccak.rc.toList a

theorem p1600_two_rounds_eq (rounds : Nat) (a : State) :
    p1600TwoRounds rounds a = specKeccakP rounds a :=
  twoRoundLoop_eq_foldl Spec.Keccak.round _ a

theorem f1600_two_rounds_eq (a : State) :
    f1600TwoRounds a = Spec.Keccak.permute a := by
  unfold f1600TwoRounds Spec.Keccak.permute
  rw [twoRoundLoop_eq_foldl, ← Array.foldl_toList]

end Keccak.SingleState
