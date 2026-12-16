import Aeneas
import KeccakExtracted.Types
import KeccakExtracted.Funs
import Spec.Shake256

open Aeneas Aeneas.Std Result ControlFlow Error

/-!
# Functional refinement proofs for Charon+Aeneas-extracted RustCrypto `keccak`

Proves complete functional equivalence between the extracted Aeneas Lean 4
definitions in `KeccakExtracted.Funs` and the FIPS 202 specification in
`Spec.Keccak` (`Spec/Shake256.lean`):

1. `consts_RC_eq_spec` / `u64_laneSize_RC_eq_spec`: extracted round constants
   `keccak.consts.RC` and `keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC`
   match `Spec.Keccak.rc`.
2. `soft_round_eq_spec`: one iteration of
   `keccak.backends.soft.keccak_p_inline_loop0.body` terminates without panic
   and refines `Spec.Keccak.round`.
3. `soft_keccak_p_inline_eq_spec` / `soft_keccak_p_eq_spec`: for any
   `ROUNDS ≤ 24`, `keccak.backends.soft.keccak_p_inline` and
   `keccak.backends.soft.keccak_p` terminate without panic and refine the last
   `ROUNDS` rounds of `Spec.Keccak.round`.
4. `soft_f1600_eq_spec` / `soft_f1600_lanes_eq_spec`: 24-round
   `keccak.backends.soft.keccak_p 24#usize` terminates without panic and equals
   `Spec.Keccak.permute` on every lane.
5. `soft_backend_get_p1600_eq_spec` / `soft_backend_get_f1600_eq_spec`:
   `keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.{get_p1600,get_f1600}`
   terminate without panic and refine `Spec.Keccak`.
-/

namespace KeccakExtracted.Proofs

/-! ## State conversion and basic helpers -/

/-- Convert an Aeneas 25-lane `[u64; 25]` state into `Spec.Keccak.State`. -/
def toSpecState (s : Aeneas.Std.Array Std.U64 25#usize) : Spec.Keccak.State :=
  (s.val.map (·.bv)).toArray

@[simp]
theorem toSpecState_size (s : Aeneas.Std.Array Std.U64 25#usize) :
    (toSpecState s).size = 25 := by
  simp [toSpecState, s.property]

theorem toSpecState_getElem! (s : Aeneas.Std.Array Std.U64 25#usize) (i : Nat) (hi : i < 25) :
    (toSpecState s)[i]! = (s.val[i]'(by rw [s.property]; exact hi)).bv := by
  have hsz : i < (toSpecState s).size := by simpa [toSpecState_size] using hi
  rw [getElem!_pos _ i hsz]
  simp [toSpecState]

private theorem specState_ext25 (a b : Spec.Keccak.State)
    (ha : a.size = 25) (hb : b.size = 25)
    (h : ∀ i, i < 25 → a[i]! = b[i]!) : a = b := by
  apply _root_.Array.ext
  · rw [ha, hb]
  · intro i hi1 hi2
    have hi : i < 25 := by omega
    have hEq := h i hi
    rwa [getElem!_pos a i hi1, getElem!_pos b i hi2] at hEq

private theorem spec_round_size (a : Spec.Keccak.State) (rcVal : Spec.Keccak.Lane) :
    (Spec.Keccak.round a rcVal).size = 25 := by
  simp [Spec.Keccak.round, Id.run, Pure.pure]

private theorem spec_round_at (a : Spec.Keccak.State) (rcVal : Spec.Keccak.Lane)
    (i : Nat) (hi : i < 25) :
    (Spec.Keccak.round a rcVal)[i]! =
      let b := _root_.Array.ofFn (n := 25) fun j => Spec.Keccak.rhoPi a j.val
      if i = 0 then Spec.Keccak.chi b i ^^^ rcVal else Spec.Keccak.chi b i := by
  simp only [Spec.Keccak.round, Id.run, Pure.pure]
  rw [getElem!_pos _ i (by simpa using hi), _root_.Array.getElem_ofFn]

private theorem u64_xor_bv (a b : Std.U64) : (a ^^^ b).bv = a.bv ^^^ b.bv := rfl
private theorem u64_and_bv (a b : Std.U64) : (a &&& b).bv = a.bv &&& b.bv := rfl
private theorem u64_not_bv (a : Std.U64) : (~~~a).bv = ~~~a.bv := rfl
private theorem u64_rotl_bv (a : Std.U64) (n : Std.U32) :
    (core.num.U64.rotate_left a n).bv = a.bv.rotateLeft n.val := rfl

private theorem bv_rotateLeft_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  ext i
  simp [BitVec.getElem_rotateLeft]

private theorem spec_to_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ x, m = ok x ∧ p x := by
  refine Result.cases (motive := fun r => r ⦃ p ⦄ → ∃ x, r = ok x ∧ p x) m ?_ ?_ ?_ h
  · intro x hx; exact ⟨x, rfl, (WP.spec_ok x).mp hx⟩
  · intro e k hk; exact False.elim ((WP.spec_vis e k).mp hk)
  · intro hd; exact False.elim (WP.spec_div.mp hd)

private theorem array_index_usize_ok {α : Type _} {n : Std.Usize}
    (v : Aeneas.Std.Array α n) (i : Std.Usize) (hi : i.val < n.val) :
    Array.index_usize v i = ok (v.val[i.val]'(by rw [v.property]; exact hi)) := by
  have ⟨x, hx, heq⟩ := spec_to_ok (Array.index_usize_spec v i (by simp [v.property, hi]))
  rw [hx, heq]

private theorem array_update_ok {α : Type _} {n : Std.Usize}
    (v : Aeneas.Std.Array α n) (i : Std.Usize) (x : α) (hi : i.val < n.val) :
    Array.update v i x = ok (v.set i x) := by
  have ⟨nv, hnv, heq⟩ := spec_to_ok (Array.update_spec v i x (by simp [v.property, hi]))
  rw [hnv, heq]

private theorem array_index_mut_usize_ok {α : Type _} {n : Std.Usize}
    (v : Aeneas.Std.Array α n) (i : Std.Usize) (hi : i.val < n.val) :
    Array.index_mut_usize v i =
      ok (v.val[i.val]'(by rw [v.property]; exact hi), v.set i) := by
  simp only [Array.index_mut_usize, array_index_usize_ok v i hi, bind_tc_ok]

private theorem array_set_val_getElem {α : Type _} {n : Std.Usize}
    (v : Aeneas.Std.Array α n) (i : Std.Usize) (x : α) (j : Nat) (hj : j < n.val) :
    (v.set i x).val[j]'(by rw [(v.set i x).property]; exact hj) =
      if j = i.val then x else v.val[j]'(by rw [v.property]; exact hj) := by
  by_cases hji : j = i.val
  · subst hji
    simp [List.getElem_set_self]
  · simp [List.getElem_set_ne (Ne.symm hji), hji]

private theorem range_next_some_ok (s e : Std.Usize) (hlt : s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e } =
      ok (some s, { start := UScalar.ofNatCore (s.val + 1) (by scalar_tac), «end» := e }) := by
  have hspec := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl)
    (fun x y => by simp [core.cmp.impls.PartialOrdUsize.lt])
    { start := s, «end» := e } hlt
  have ⟨r, hr, hpost⟩ := spec_to_ok hspec
  rw [hr]
  rcases r with ⟨o, ⟨st', en'⟩⟩
  rcases hpost with ⟨ho, hstart, hend⟩
  simp only at ho hstart hend
  subst ho
  subst hend
  congr 1
  congr 1
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  exact hstart

private theorem range_next_none_ok (s e : Std.Usize) (hge : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  have hspec := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := .Usize)
    (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun x y => by simp [core.cmp.impls.PartialOrdUsize.lt])
    { start := s, «end» := e } hge
  have ⟨r, hr, hpost⟩ := spec_to_ok hspec
  rw [hr]
  rcases r with ⟨o, it'⟩
  rcases hpost with ⟨ho, hit⟩
  subst ho; subst hit; rfl

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ UScalar.max .Usize) :
    a + b = ok (UScalar.ofNatCore (a.val + b.val) (by scalar_tac)) := by
  have ⟨z, hz, hval⟩ := spec_to_ok (UScalar.add_spec (x := a) (y := b) h)
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  exact hval

private theorem usize_mul_ok (a b : Std.Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    a * b = ok (UScalar.ofNatCore (a.val * b.val) (by scalar_tac)) := by
  have ⟨z, hz, hval⟩ := spec_to_ok (UScalar.mul_spec (x := a) (y := b) h)
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  exact hval

private theorem usize_rem_ok (a b : Std.Usize) (hb : b.val ≠ 0) :
    a % b = ok (UScalar.ofNatCore (a.val % b.val) (by
      have hlt : a.val % b.val < b.val := Nat.mod_lt a.val (Nat.pos_of_ne_zero hb)
      scalar_tac)) := by
  have ⟨z, hz, hval⟩ := spec_to_ok (UScalar.rem_spec (x := a) (y := b) hb)
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  exact hval

/-! ## Section 1: Round constants (`keccak.consts.RC` and `U64::RC`) -/

/-- `keccak.consts.RC` equals `Spec.Keccak.rc`. -/
theorem consts_RC_eq_spec :
    (keccak.consts.RC.val.map (·.bv)).toArray = Spec.Keccak.rc := by
  unfold keccak.consts.RC Spec.Keccak.rc
  rfl

/-- Every lane of `keccak.consts.RC` equals the corresponding entry of `Spec.Keccak.rc`. -/
theorem consts_RC_lane_eq (i : Nat) (hi : i < 24) :
    (keccak.consts.RC.val[i]'(by rw [keccak.consts.RC.property]; exact hi)).bv =
      Spec.Keccak.rc[i]! := by
  have h := congrArg (fun a : _root_.Array (BitVec 64) => a[i]!) consts_RC_eq_spec
  rw [← h]
  have hsz : i < (keccak.consts.RC.val.map (·.bv)).toArray.size := by
    simp [keccak.consts.RC.property, hi]
  rw [getElem!_pos _ i hsz]
  simp

private theorem u64_RC_loop_body_step
    (res : Aeneas.Std.Array Std.U64 24#usize) (i : Std.Usize) (hilt : i.val < 24) :
    keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body res i =
      ok (ControlFlow.cont
        (res.set i (keccak.consts.RC.val[i.val]'(by rw [keccak.consts.RC.property]; exact hilt)),
         UScalar.ofNatCore (i.val + (1#usize).val) (by scalar_tac))) := by
  unfold keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body
  have hlen : (Slice.len (Array.to_slice res)).val = 24 := by
    simp [Slice.len, Array.to_slice, res.property]
  have hlt : i < Slice.len (Array.to_slice res) := by
    change i.val < (Slice.len (Array.to_slice res)).val
    omega
  simp only [lift, bind_ok, hlt, ite_true]
  rw [array_index_usize_ok keccak.consts.RC i hilt, bind_ok]
  rw [array_update_ok res i _ hilt, bind_ok]
  rw [usize_add_ok i 1#usize (by scalar_tac), bind_ok]

private theorem u64_RC_loop_body_done
    (res : Aeneas.Std.Array Std.U64 24#usize) (i : Std.Usize) (hi24 : i.val = 24) :
    keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body res i =
      ok (ControlFlow.done res) := by
  unfold keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop.body
  have hlen : (Slice.len (Array.to_slice res)).val = 24 := by
    simp [Slice.len, Array.to_slice, res.property]
  have hnot : ¬ (i < Slice.len (Array.to_slice res)) := by
    change ¬ (i.val < (Slice.len (Array.to_slice res)).val)
    omega
  simp only [lift, bind_ok, hnot, ite_false]

private theorem u64_RC_loop_spec_aux :
    ∀ (rem : Nat) (res : Aeneas.Std.Array Std.U64 24#usize) (i : Std.Usize),
      i.val ≤ 24 → rem = 24 - i.val →
      ∃ out,
        keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop res i = ok out ∧
        ∀ j (hj : j < 24),
          out.val[j]'(by rw [out.property]; exact hj) =
            if j < i.val then res.val[j]'(by rw [res.property]; exact hj)
            else keccak.consts.RC.val[j]'(by rw [keccak.consts.RC.property]; exact hj)
  | 0, res, i, hi, hrem => by
    have hi24 : i.val = 24 := by omega
    refine ⟨res, ?_, ?_⟩
    · unfold keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop
      rw [loop]; dsimp only
      rw [u64_RC_loop_body_done res i hi24, bind_ok]
    · intro j hj
      have : j < i.val := by omega
      simp [this]
  | rem + 1, res, i, hi, hrem => by
    have hilt : i.val < 24 := by omega
    let rc_i := keccak.consts.RC.val[i.val]'(by rw [keccak.consts.RC.property]; exact hilt)
    let res' := res.set i rc_i
    let i' : Std.Usize := UScalar.ofNatCore (i.val + (1#usize).val) (by scalar_tac)
    have hi'_val : i'.val = i.val + 1 := by
      simp [i', UScalar.ofNatCore_val_eq]
    have ⟨out, hout, hvals⟩ := u64_RC_loop_spec_aux rem res' i' (by omega) (by omega)
    refine ⟨out, ?_, ?_⟩
    · unfold keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC_loop
      rw [loop]; dsimp only
      rw [u64_RC_loop_body_step res i hilt, bind_ok]; dsimp only
      exact hout
    · intro j hj
      rw [hvals j hj, hi'_val]
      by_cases hji : j = i.val
      · subst hji
        simp [res', rc_i]
      · by_cases hjlt : j < i.val
        · have hjlt1 : j < i.val + 1 := by omega
          simp only [hjlt, hjlt1, ite_true]
          have := array_set_val_getElem res i rc_i j hj
          simpa [res', hji] using this
        · have hnot1 : ¬ (j < i.val + 1) := by omega
          simp [hjlt, hnot1]

/-- `keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC` terminates without panic
and equals `keccak.consts.RC` (and therefore `Spec.Keccak.rc`). -/
theorem u64_laneSize_RC_eq_spec :
    ∃ s,
      keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC = ok s ∧
      s.val = keccak.consts.RC.val ∧
      (s.val.map (·.bv)).toArray = Spec.Keccak.rc := by
  have ⟨out, hout, hvals⟩ :=
    u64_RC_loop_spec_aux 24 (Array.repeat 24#usize 0#u64) 0#usize (by decide) (by decide)
  have hout_val : out.val = keccak.consts.RC.val := by
    apply List.ext_getElem
    · rw [out.property, keccak.consts.RC.property]
    · intro j hj1 hj2
      have hj : j < 24 := by rw [out.property] at hj1; exact hj1
      simpa using hvals j hj
  refine ⟨Array.to_slice out, ?_, ?_, ?_⟩
  · unfold keccak.U64.Insts.KeccakBackendsSoftLaneSize.RC
    dsimp only
    rw [hout, bind_ok]
  · simp [Array.to_slice, hout_val]
  · simp [Array.to_slice, hout_val, consts_RC_eq_spec]

/-! ## Section 2: Theta step (`loop0` and `loop1`) -/

private def parityTail (a : Spec.Keccak.State) (x : Nat) : Nat → Spec.Keccak.Lane
  | 0 => 0
  | 1 => a[20 + x]!
  | 2 => a[15 + x]! ^^^ a[20 + x]!
  | 3 => a[10 + x]! ^^^ a[15 + x]! ^^^ a[20 + x]!
  | 4 => a[5 + x]! ^^^ a[10 + x]! ^^^ a[15 + x]! ^^^ a[20 + x]!
  | _ => a[x]! ^^^ a[5 + x]! ^^^ a[10 + x]! ^^^ a[15 + x]! ^^^ a[20 + x]!

private theorem loop0_loop0_step
    (state : Aeneas.Std.Array Std.U64 25#usize)
    (array : Aeneas.Std.Array Std.U64 5#usize)
    (x y : Std.Usize) (hx : x.val < 5) (hy : y.val < 5) :
    keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0.body
      keccak.U64.Insts.KeccakBackendsSoftLaneSize state x
      { start := y, «end» := 5#usize } array =
    ok (ControlFlow.cont
      ({ start := UScalar.ofNatCore (y.val + 1) (by scalar_tac), «end» := 5#usize },
       array.set x
         ((array.val[x.val]'(by rw [array.property]; exact hx)) ^^^
          (state.val[5 * y.val + x.val]'(by rw [state.property]; scalar_tac))))) := by
  unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0.body
  rw [range_next_some_ok y 5#usize hy]; simp only [bind_ok, uncurry_apply_pair]
  rw [array_index_mut_usize_ok array x hx]; simp only [bind_ok, uncurry_apply_pair]
  rw [usize_mul_ok 5#usize y (by scalar_tac), bind_ok]
  rw [usize_add_ok _ x (by simp [UScalar.ofNatCore_val_eq]; scalar_tac), bind_ok]
  rw [array_index_usize_ok state _ (by simp [UScalar.ofNatCore_val_eq]; scalar_tac), bind_ok]
  simp only [U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign, bind_ok, UScalar.ofNatCore_val_eq]

private theorem loop0_loop0_spec_aux :
    ∀ (rem : Nat) (y : Std.Usize)
      (state : Aeneas.Std.Array Std.U64 25#usize)
      (array : Aeneas.Std.Array Std.U64 5#usize)
      (x : Std.Usize) (hx : x.val < 5),
      y.val ≤ 5 → rem = 5 - y.val →
      ∃ array',
        keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := y, «end» := 5#usize } state array x = ok array' ∧
        ∀ j (hj : j < 5),
          (array'.val[j]'(by rw [array'.property]; exact hj)).bv =
            if j = x.val then
              (array.val[x.val]'(by rw [array.property]; exact hx)).bv ^^^
                parityTail (toSpecState state) x.val rem
            else (array.val[j]'(by rw [array.property]; exact hj)).bv
  | 0, y, state, array, x, hx, hy, hrem => by
    have hy5 : y.val = 5 := by omega
    refine ⟨array, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0.body
      rw [range_next_none_ok y 5#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro j hj
      by_cases hjx : j = x.val
      · simp [hjx, parityTail]
      · simp [hjx]
  | rem + 1, y, state, array, x, hx, hy, hrem => by
    have hylt : y.val < 5 := by omega
    let cur := state.val[5 * y.val + x.val]'(by rw [state.property]; scalar_tac)
    let array1 := array.set x ((array.val[x.val]'(by rw [array.property]; exact hx)) ^^^ cur)
    let y' : Std.Usize := UScalar.ofNatCore (y.val + 1) (by scalar_tac)
    have hy'_val : y'.val = y.val + 1 := UScalar.ofNatCore_val_eq _
    have ⟨array', hout, hvals⟩ := loop0_loop0_spec_aux rem y' state array1 x hx (by omega) (by omega)
    refine ⟨array', ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
      rw [loop]; dsimp only
      rw [loop0_loop0_step state array x y hx hylt]; simp only [bind_ok]
      exact hout
    · intro j hj
      rw [hvals j hj]
      have hset := array_set_val_getElem array x
        ((array.val[x.val]'(by rw [array.property]; exact hx)) ^^^ cur) j hj
      by_cases hjx : j = x.val
      · simp only [hjx, ite_true]
        have hsetx : array1.val[x.val]'(by rw [array1.property]; exact hx) =
            (array.val[x.val]'(by rw [array.property]; exact hx)) ^^^ cur := by
          simp [array1]
        rw [hsetx]
        change ((array.val[x.val]'(by rw [array.property]; exact hx)).bv ^^^ cur.bv) ^^^
            parityTail (toSpecState state) x.val rem = _
        rw [BitVec.xor_assoc]
        congr 1
        have hcur : cur.bv = (toSpecState state)[5 * y.val + x.val]! :=
          (toSpecState_getElem! state (5 * y.val + x.val) (by omega)).symm
        rw [hcur]
        match rem, hrem with
        | 0, h =>
          have : y.val = 4 := by omega
          simp [this, parityTail]
        | 1, h =>
          have : y.val = 3 := by omega
          simp [this, parityTail]
        | 2, h =>
          have : y.val = 2 := by omega
          simp [this, parityTail, BitVec.xor_assoc]
        | 3, h =>
          have : y.val = 1 := by omega
          simp [this, parityTail, BitVec.xor_assoc]
        | 4, h =>
          have : y.val = 0 := by omega
          simp [this, parityTail, BitVec.xor_assoc]
        | _ + 5, h => omega
      · simp only [hjx, ite_false]
        have hsetj : array1.val[j]'(by rw [array1.property]; exact hj) =
            array.val[j]'(by rw [array.property]; exact hj) := by
          simpa [array1, hjx] using hset
        rw [hsetj]

private theorem loop0_loop0_spec
    (state : Aeneas.Std.Array Std.U64 25#usize)
    (array : Aeneas.Std.Array Std.U64 5#usize)
    (x : Std.Usize) (hx : x.val < 5)
    (hzero : (array.val[x.val]'(by rw [array.property]; exact hx)).bv = 0) :
    ∃ array',
      keccak.backends.soft.keccak_p_inline_loop0_loop0_loop0
        keccak.U64.Insts.KeccakBackendsSoftLaneSize
        { start := 0#usize, «end» := 5#usize } state array x = ok array' ∧
      ∀ j (hj : j < 5),
        (array'.val[j]'(by rw [array'.property]; exact hj)).bv =
          if j = x.val then Spec.Keccak.parity (toSpecState state) x.val
          else (array.val[j]'(by rw [array.property]; exact hj)).bv := by
  have ⟨array', hok, hvals⟩ := loop0_loop0_spec_aux 5 0#usize state array x hx (by decide) (by decide)
  refine ⟨array', hok, ?_⟩
  intro j hj
  rw [hvals j hj]
  by_cases hjx : j = x.val
  · simp only [hjx, ite_true, hzero, parityTail, Spec.Keccak.parity]
    have h1 : 5 + x.val = x.val + 5 := by omega
    have h2 : 10 + x.val = x.val + 10 := by omega
    have h3 : 15 + x.val = x.val + 15 := by omega
    have h4 : 20 + x.val = x.val + 20 := by omega
    simp [h1, h2, h3, h4, BitVec.xor_assoc]
  · simp [hjx]

private theorem loop0_spec_aux :
    ∀ (rem : Nat) (k : Std.Usize)
      (state : Aeneas.Std.Array Std.U64 25#usize)
      (array : Aeneas.Std.Array Std.U64 5#usize),
      k.val ≤ 5 → rem = 5 - k.val →
      (∀ j (hj : j < 5), k.val ≤ j → (array.val[j]'(by rw [array.property]; exact hj)).bv = 0) →
      (∀ j (hj : j < 5), j < k.val →
        (array.val[j]'(by rw [array.property]; exact hj)).bv = Spec.Keccak.parity (toSpecState state) j) →
      ∃ array1,
        keccak.backends.soft.keccak_p_inline_loop0_loop0
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := k, «end» := 5#usize } state array = ok array1 ∧
        ∀ j (hj : j < 5),
          (array1.val[j]'(by rw [array1.property]; exact hj)).bv =
            Spec.Keccak.parity (toSpecState state) j
  | 0, k, state, array, hk, hrem, _, hdone => by
    have hk5 : k.val = 5 := by omega
    refine ⟨array, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop0
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop0.body
      rw [range_next_none_ok k 5#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro j hj
      exact hdone j hj (by omega)
  | rem + 1, k, state, array, hk, hrem, hzero, hdone => by
    have hklt : k.val < 5 := by omega
    have ⟨array', hstep, hvals⟩ := loop0_loop0_spec state array k hklt (hzero k.val hklt (Nat.le_refl _))
    let k' : Std.Usize := UScalar.ofNatCore (k.val + 1) (by scalar_tac)
    have hk'_val : k'.val = k.val + 1 := UScalar.ofNatCore_val_eq _
    have ⟨array1, hout, hfinal⟩ := loop0_spec_aux rem k' state array'
      (by omega) (by omega)
      (by
        intro j hj hkj
        rw [hvals j hj]
        have hne : j ≠ k.val := by omega
        simp only [hne, ite_false]
        exact hzero j hj (by omega))
      (by
        intro j hj hkj
        rw [hvals j hj]
        by_cases hjk : j = k.val
        · subst hjk; simp
        · simp only [hjk, ite_false]
          exact hdone j hj (by omega))
    have hbody :
        keccak.backends.soft.keccak_p_inline_loop0_loop0.body
          keccak.U64.Insts.KeccakBackendsSoftLaneSize state
          { start := k, «end» := 5#usize } array =
        ok (ControlFlow.cont ({ start := k', «end» := 5#usize }, array')) := by
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop0.body
      rw [range_next_some_ok k 5#usize hklt]; simp only [bind_ok, uncurry_apply_pair]
      rw [hstep, bind_ok]
    refine ⟨array1, ?_, hfinal⟩
    unfold keccak.backends.soft.keccak_p_inline_loop0_loop0
    rw [loop]; dsimp only
    rw [hbody, bind_ok]; dsimp only
    exact hout

private theorem loop1_loop0_step
    (state : Aeneas.Std.Array Std.U64 25#usize)
    (x y : Std.Usize) (t1 t2 : Std.U64) (hx : x.val < 5) (hy : y.val < 5) :
    keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body
      keccak.U64.Insts.KeccakBackendsSoftLaneSize x t1 t2
      { start := y, «end» := 5#usize } state =
    ok (ControlFlow.cont
      ({ start := UScalar.ofNatCore (y.val + 1) (by scalar_tac), «end» := 5#usize },
       state.set (UScalar.ofNatCore (5 * y.val + x.val) (by scalar_tac))
         ((state.val[5 * y.val + x.val]'(by rw [state.property]; scalar_tac)) ^^^ (t1 ^^^ t2)))) := by
  unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body
  rw [range_next_some_ok y 5#usize hy]; simp only [bind_ok, uncurry_apply_pair]
  rw [usize_mul_ok 5#usize y (by scalar_tac), bind_ok]
  rw [usize_add_ok _ x (by simp [UScalar.ofNatCore_val_eq]; scalar_tac), bind_ok]
  rw [array_index_mut_usize_ok state _ (by simp [UScalar.ofNatCore_val_eq]; scalar_tac)]
  simp only [bind_ok, uncurry_apply_pair]
  simp only [U64.Insts.CoreOpsBitBitXorU64U64.bitxor,
    U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign, bind_ok, UScalar.ofNatCore_val_eq]

private theorem loop1_loop0_spec_aux :
    ∀ (rem : Nat) (y : Std.Usize)
      (state : Aeneas.Std.Array Std.U64 25#usize)
      (x : Std.Usize) (t1 t2 : Std.U64),
      x.val < 5 → y.val ≤ 5 → rem = 5 - y.val →
      ∃ state',
        keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := y, «end» := 5#usize } state x t1 t2 = ok state' ∧
        ∀ i (hi : i < 25),
          (state'.val[i]'(by rw [state'.property]; exact hi)).bv =
            if i % 5 = x.val ∧ y.val ≤ i / 5 then
              (state.val[i]'(by rw [state.property]; exact hi)).bv ^^^ (t1.bv ^^^ t2.bv)
            else
              (state.val[i]'(by rw [state.property]; exact hi)).bv
  | 0, y, state, x, t1, t2, _, hy, hrem => by
    have hy5 : y.val = 5 := by omega
    refine ⟨state, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0.body
      rw [range_next_none_ok y 5#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro i hi
      have hdiv : ¬ (5 ≤ i / 5) := by omega
      simp [hy5, hdiv]
  | rem + 1, y, state, x, t1, t2, hx, hy, hrem => by
    have hylt : y.val < 5 := by omega
    let idx : Std.Usize := UScalar.ofNatCore (5 * y.val + x.val) (by scalar_tac)
    have hidx_val : idx.val = 5 * y.val + x.val := UScalar.ofNatCore_val_eq _
    let state1 := state.set idx ((state.val[5 * y.val + x.val]'(by rw [state.property]; scalar_tac)) ^^^ (t1 ^^^ t2))
    let y' : Std.Usize := UScalar.ofNatCore (y.val + 1) (by scalar_tac)
    have hy'_val : y'.val = y.val + 1 := UScalar.ofNatCore_val_eq _
    have ⟨state', hout, hvals⟩ := loop1_loop0_spec_aux rem y' state1 x t1 t2 hx (by omega) (by omega)
    refine ⟨state', ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1_loop0
      rw [loop]; dsimp only
      rw [loop1_loop0_step state x y t1 t2 hx hylt]; simp only [bind_ok]
      exact hout
    · intro i hi
      rw [hvals i hi, hy'_val]
      have hset := array_set_val_getElem state idx
        ((state.val[5 * y.val + x.val]'(by rw [state.property]; scalar_tac)) ^^^ (t1 ^^^ t2)) i hi
      rw [hidx_val] at hset
      by_cases hi_eq : i = 5 * y.val + x.val
      · subst hi_eq
        have hmod : (5 * y.val + x.val) % 5 = x.val := by omega
        have hdiv : (5 * y.val + x.val) / 5 = y.val := by omega
        have hnot : ¬ (y.val + 1 ≤ y.val) := by omega
        simp only [hmod, hdiv, hnot, and_false, ite_false, ite_true, Nat.le_refl, and_self]
        change (state1.val[5 * y.val + x.val]'(by rw [state1.property]; scalar_tac)).bv = _
        rw [hset]
        simp
      · have hset' : state1.val[i]'(by rw [state1.property]; exact hi) =
            state.val[i]'(by rw [state.property]; exact hi) := by
          simpa [state1, hi_eq] using hset
        rw [hset']
        by_cases hcond : i % 5 = x.val ∧ y.val ≤ i / 5
        · have hge : y.val + 1 ≤ i / 5 := by omega
          simp [hcond, hge]
        · have hnot : ¬ (i % 5 = x.val ∧ y.val + 1 ≤ i / 5) := by omega
          simp only [hcond, hnot, ite_false]

private theorem loop1_spec_aux :
    ∀ (rem : Nat) (k : Std.Usize)
      (state0 state : Aeneas.Std.Array Std.U64 25#usize)
      (array : Aeneas.Std.Array Std.U64 5#usize),
      k.val ≤ 5 → rem = 5 - k.val →
      (∀ j (hj : j < 5), (array.val[j]'(by rw [array.property]; exact hj)).bv = Spec.Keccak.parity (toSpecState state0) j) →
      (∀ i (hi : i < 25),
        (state.val[i]'(by rw [state.property]; exact hi)).bv =
          if i % 5 < k.val then Spec.Keccak.theta (toSpecState state0) i
          else (toSpecState state0)[i]!) →
      ∃ state1,
        keccak.backends.soft.keccak_p_inline_loop0_loop1
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := k, «end» := 5#usize } state array = ok state1 ∧
        ∀ i (hi : i < 25),
          (state1.val[i]'(by rw [state1.property]; exact hi)).bv =
            Spec.Keccak.theta (toSpecState state0) i
  | 0, k, state0, state, array, hk, hrem, _, hst => by
    have hk5 : k.val = 5 := by omega
    refine ⟨state, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop1
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop1.body
      rw [range_next_none_ok k 5#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro i hi
      rw [hst i hi]
      have : i % 5 < k.val := by omega
      simp [this]
  | rem + 1, k, state0, state, array, hk, hrem, harr, hst => by
    have hklt : k.val < 5 := by omega
    have hm4 : (k.val + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
    have hm1 : (k.val + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
    let t1 := array.val[(k.val + 4) % 5]'(by rw [array.property]; exact hm4)
    let t := array.val[(k.val + 1) % 5]'(by rw [array.property]; exact hm1)
    let t2 := core.num.U64.rotate_left t 1#u32
    have ⟨state', hinner, hvals⟩ := loop1_loop0_spec_aux 5 0#usize state k t1 t2 hklt (by decide) (by decide)
    let k' : Std.Usize := UScalar.ofNatCore (k.val + 1) (by scalar_tac)
    have hk'_val : k'.val = k.val + 1 := UScalar.ofNatCore_val_eq _
    have ⟨state1, hout, hfinal⟩ := loop1_spec_aux rem k' state0 state' array
      (by omega) (by omega) harr
      (by
        intro i hi
        rw [hvals i hi, hk'_val]
        have h0le : (0#usize).val ≤ i / 5 := by scalar_tac
        simp only [h0le, and_true]
        by_cases hmod : i % 5 = k.val
        · have hnotk : ¬ (i % 5 < k.val) := by omega
          simp only [hmod, ite_true, Nat.lt_add_one]
          rw [hst i hi]
          simp only [hnotk, ite_false]
          simp only [Spec.Keccak.theta, Spec.Keccak.delta, hmod, t1, t2, t, u64_rotl_bv]
          rw [harr _ hm4, harr _ hm1]
          rfl
        · simp only [hmod, ite_false]
          rw [hst i hi]
          have hiff : (i % 5 < k.val) ↔ (i % 5 < k.val + 1) := by omega
          simp [hiff])
    have hbody :
        keccak.backends.soft.keccak_p_inline_loop0_loop1.body
          keccak.U64.Insts.KeccakBackendsSoftLaneSize array
          { start := k, «end» := 5#usize } state =
        ok (ControlFlow.cont ({ start := k', «end» := 5#usize }, state')) := by
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop1.body
      rw [range_next_some_ok k 5#usize hklt]; simp only [bind_ok, uncurry_apply_pair]
      rw [usize_add_ok k 4#usize (by scalar_tac), bind_ok]
      rw [usize_rem_ok _ 5#usize (by decide), bind_ok]
      rw [array_index_usize_ok array _ (by simp [UScalar.ofNatCore_val_eq]; exact hm4), bind_ok]
      rw [usize_add_ok k 1#usize (by scalar_tac), bind_ok]
      rw [usize_rem_ok _ 5#usize (by decide), bind_ok]
      rw [array_index_usize_ok array _ (by simp [UScalar.ofNatCore_val_eq]; exact hm1), bind_ok]
      have hrot : keccak.U64.Insts.KeccakBackendsSoftLaneSize.rotate_left
          (array.val[(k.val + 1) % 5]'(by rw [array.property]; exact hm1)) 1#u32 = ok t2 := rfl
      simp only [UScalar.ofNatCore_val_eq]
      rw [hrot, bind_ok, hinner, bind_ok]
    refine ⟨state1, ?_, hfinal⟩
    unfold keccak.backends.soft.keccak_p_inline_loop0_loop1
    rw [loop]; dsimp only
    rw [hbody, bind_ok]; dsimp only
    exact hout

/-! ## Section 3: Rho + Pi step (`loop2`) -/

private def piTable : _root_.Array Nat := #[
  10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
]

private def rhoTable : _root_.Array Nat := #[
  1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
]

private theorem consts_PI_val (k : Nat) (hk : k < 24) :
    (keccak.consts.PI.val[k]'(by rw [keccak.consts.PI.property]; exact hk)).val = piTable[k]! := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ =>
    unfold keccak.consts.PI piTable
    rfl
  | _ + 24, h => omega

private theorem consts_PI_lt25 (k : Nat) (hk : k < 24) :
    (keccak.consts.PI.val[k]'(by rw [keccak.consts.PI.property]; exact hk)).val < 25 := by
  rw [consts_PI_val k hk]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ =>
    decide
  | _ + 24, h => omega

private theorem consts_RHO_val (k : Nat) (hk : k < 24) :
    (keccak.consts.RHO.val[k]'(by rw [keccak.consts.RHO.property]; exact hk)).val = rhoTable[k]! := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ =>
    unfold keccak.consts.RHO rhoTable
    rfl
  | _ + 24, h => omega

private def rhoPiPure {α : Type} (rot : α → Nat → α) (st : Fin 25 → α) (last : α) :
    Nat → (Fin 25 → α)
  | 0 => st
  | k + 1 =>
    let idx := 23 - k
    let dst := piTable[idx]!
    let saved := st ⟨dst % 25, Nat.mod_lt _ (by decide)⟩
    let st' := fun j : Fin 25 =>
      if j.val = dst then rot last rhoTable[idx]! else st j
    rhoPiPure rot st' saved k

private theorem rhoPiPure_at {α : Type} (rot : α → Nat → α) (st : Fin 25 → α) (j : Fin 25) :
    rhoPiPure rot st (st ⟨1, by decide⟩) 24 j =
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

private theorem loop2_spec_aux :
    ∀ (rem : Nat) (k : Std.Usize)
      (state : Aeneas.Std.Array Std.U64 25#usize)
      (array : Aeneas.Std.Array Std.U64 5#usize)
      (last : Std.U64),
      k.val ≤ 24 → rem = 24 - k.val →
      ∃ state' array',
        keccak.backends.soft.keccak_p_inline_loop0_loop2
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := k, «end» := 24#usize } state array last = ok (state', array') ∧
        ∀ j : Fin 25,
          (state'.val[j.val]'(by rw [state'.property]; exact j.isLt)).bv =
            rhoPiPure BitVec.rotateLeft
              (fun m : Fin 25 => (state.val[m.val]'(by rw [state.property]; exact m.isLt)).bv)
              last.bv rem j
  | 0, k, state, array, last, hk, hrem => by
    have hk24 : k.val = 24 := by omega
    refine ⟨state, array, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop2
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop2.body
      rw [range_next_none_ok k 24#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro j; rfl
  | rem + 1, k, state, array, last, hk, hrem => by
    have hklt : k.val < 24 := by omega
    let dstU := keccak.consts.PI.val[k.val]'(by rw [keccak.consts.PI.property]; exact hklt)
    have hdstLt : dstU.val < 25 := consts_PI_lt25 k.val hklt
    let savedU := state.val[dstU.val]'(by rw [state.property]; exact hdstLt)
    let array1 := array.set 0#usize savedU
    let rhoU := keccak.consts.RHO.val[k.val]'(by rw [keccak.consts.RHO.property]; exact hklt)
    let rotU := core.num.U64.rotate_left last rhoU
    let state1 := state.set dstU rotU
    let k' : Std.Usize := UScalar.ofNatCore (k.val + 1) (by scalar_tac)
    have hk'_val : k'.val = k.val + 1 := UScalar.ofNatCore_val_eq _
    have hlast1 : array1.val[0]'(by rw [array1.property]; decide) = savedU := by
      simp [array1]
    have ⟨state', array', hout, hvals⟩ := loop2_spec_aux rem k' state1 array1 savedU
      (by omega) (by omega)
    have hbody :
        keccak.backends.soft.keccak_p_inline_loop0_loop2.body
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := k, «end» := 24#usize } state array last =
        ok (ControlFlow.cont ({ start := k', «end» := 24#usize }, state1, array1, savedU)) := by
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop2.body
      rw [range_next_some_ok k 24#usize hklt]; simp only [bind_ok, uncurry_apply_pair]
      rw [array_index_usize_ok keccak.consts.PI k hklt, bind_ok]
      rw [array_index_usize_ok state dstU hdstLt, bind_ok]
      rw [array_update_ok array 0#usize savedU (by decide), bind_ok]
      rw [array_index_usize_ok keccak.consts.RHO k hklt, bind_ok]
      have hrot : keccak.U64.Insts.KeccakBackendsSoftLaneSize.rotate_left last rhoU = ok rotU := rfl
      rw [hrot, bind_ok]
      rw [array_update_ok state dstU rotU hdstLt, bind_ok]
      rw [array_index_usize_ok array1 0#usize (by decide), bind_ok]
      simp [array1]
      exact ⟨rfl, rfl⟩
    refine ⟨state', array', ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop2
      rw [loop]; dsimp only
      rw [hbody, bind_ok]; dsimp only
      exact hout
    · intro j
      rw [hvals j]
      simp only [rhoPiPure]
      have hidx : 23 - rem = k.val := by omega
      have hdstEq : dstU.val = piTable[23 - rem]! := by
        rw [hidx]; exact consts_PI_val k.val hklt
      have hrhoEq : rhoU.val = rhoTable[23 - rem]! := by
        rw [hidx]; exact consts_RHO_val k.val hklt
      have hmodEq : piTable[23 - rem]! % 25 = dstU.val := by
        rw [← hdstEq, Nat.mod_eq_of_lt hdstLt]
      have hfun :
          (fun m : Fin 25 => (state1.val[m.val]'(by rw [state1.property]; exact m.isLt)).bv) =
          (fun m : Fin 25 =>
            if m.val = piTable[23 - rem]! then
              last.bv.rotateLeft rhoTable[23 - rem]!
            else
              (state.val[m.val]'(by rw [state.property]; exact m.isLt)).bv) := by
        funext m
        have hset := array_set_val_getElem state dstU rotU m.val m.isLt
        rw [hdstEq] at hset
        change (state1.val[m.val]'(by rw [state1.property]; exact m.isLt)).bv = _
        rw [hset]
        by_cases hmeq : m.val = piTable[23 - rem]!
        · simp [hmeq, rotU, u64_rotl_bv, hrhoEq]
        · simp [hmeq]
      have hsavedEq : savedU.bv =
          (state.val[(⟨piTable[23 - rem]! % 25, Nat.mod_lt _ (by decide)⟩ : Fin 25).val]'(by
            rw [state.property]; exact Nat.mod_lt _ (by decide))).bv := by
        simp only [savedU, hmodEq]
      rw [hfun, hsavedEq]

/-! ## Section 4: Chi step (`loop3`) -/

private theorem loop3_loop0_step
    (array : Aeneas.Std.Array Std.U64 5#usize)
    (y x : Std.Usize)
    (state : Aeneas.Std.Array Std.U64 25#usize)
    (hy : y.val + 5 ≤ 25) (hx : x.val < 5) :
    keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body
      keccak.U64.Insts.KeccakBackendsSoftLaneSize array y
      { start := x, «end» := 5#usize } state =
    ok (ControlFlow.cont
      ({ start := UScalar.ofNatCore (x.val + 1) (by scalar_tac), «end» := 5#usize },
       state.set (UScalar.ofNatCore (y.val + x.val) (by scalar_tac))
         ((array.val[x.val]'(by rw [array.property]; exact hx)) ^^^
          ((~~~(array.val[(x.val + 1) % 5]'(by rw [array.property]; exact Nat.mod_lt _ (by decide)))) &&&
           (array.val[(x.val + 2) % 5]'(by rw [array.property]; exact Nat.mod_lt _ (by decide))))))) := by
  unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body
  rw [range_next_some_ok x 5#usize hx]; simp only [bind_ok, uncurry_apply_pair]
  have hm1 : (x.val + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hm2 : (x.val + 2) % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [usize_add_ok x 1#usize (by scalar_tac), bind_ok]
  rw [usize_rem_ok _ 5#usize (by decide), bind_ok]
  rw [array_index_usize_ok array _ (by simp [UScalar.ofNatCore_val_eq]; exact hm1), bind_ok]
  simp only [U64.Insts.CoreOpsBitNotU64.not,
    U64.Insts.CoreOpsBitBitAndU64U64.bitand,
    U64.Insts.CoreOpsBitBitXorU64U64.bitxor, bind_ok]
  rw [usize_add_ok x 2#usize (by scalar_tac), bind_ok]
  rw [usize_rem_ok _ 5#usize (by decide), bind_ok]
  rw [array_index_usize_ok array _ (by simp [UScalar.ofNatCore_val_eq]; exact hm2), bind_ok]
  rw [array_index_usize_ok array x hx, bind_ok]
  rw [usize_add_ok y x (by scalar_tac), bind_ok]
  rw [array_update_ok state _ _ (by simp [UScalar.ofNatCore_val_eq]; scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq]

private theorem loop3_loop0_spec_aux :
    ∀ (rem : Nat) (x : Std.Usize)
      (b : Spec.Keccak.State) (y_step : Nat)
      (array : Aeneas.Std.Array Std.U64 5#usize)
      (y : Std.Usize)
      (state : Aeneas.Std.Array Std.U64 25#usize),
      y_step < 5 → y.val = 5 * y_step → x.val ≤ 5 → rem = 5 - x.val →
      (∀ j (hj : j < 5), (array.val[j]'(by rw [array.property]; exact hj)).bv = b[5 * y_step + j]!) →
      ∃ state',
        keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := x, «end» := 5#usize } state array y = ok state' ∧
        ∀ i (hi : i < 25),
          (state'.val[i]'(by rw [state'.property]; exact hi)).bv =
            if i / 5 = y_step ∧ x.val ≤ i % 5 then Spec.Keccak.chi b i
            else (state.val[i]'(by rw [state.property]; exact hi)).bv
  | 0, x, b, y_step, array, y, state, _, _, hx, hrem, _ => by
    have hx5 : x.val = 5 := by omega
    refine ⟨state, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0.body
      rw [range_next_none_ok x 5#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro i hi
      have hnot : ¬ (5 ≤ i % 5) := by omega
      simp [hx5, hnot]
  | rem + 1, x, b, y_step, array, y, state, hy_step, hy_eq, hx, hrem, harr => by
    have hxlt : x.val < 5 := by omega
    have hy25 : y.val + 5 ≤ 25 := by omega
    let idx : Std.Usize := UScalar.ofNatCore (y.val + x.val) (by scalar_tac)
    have hidx_val : idx.val = y.val + x.val := UScalar.ofNatCore_val_eq _
    let val :=
      (array.val[x.val]'(by rw [array.property]; exact hxlt)) ^^^
      ((~~~(array.val[(x.val + 1) % 5]'(by rw [array.property]; exact Nat.mod_lt _ (by decide)))) &&&
       (array.val[(x.val + 2) % 5]'(by rw [array.property]; exact Nat.mod_lt _ (by decide))))
    let state1 := state.set idx val
    let x' : Std.Usize := UScalar.ofNatCore (x.val + 1) (by scalar_tac)
    have hx'_val : x'.val = x.val + 1 := UScalar.ofNatCore_val_eq _
    have ⟨state', hout, hvals⟩ := loop3_loop0_spec_aux rem x' b y_step array y state1
      hy_step hy_eq (by omega) (by omega) harr
    refine ⟨state', ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
      rw [loop]; dsimp only
      rw [loop3_loop0_step array y x state hy25 hxlt]; simp only [bind_ok]
      exact hout
    · intro i hi
      rw [hvals i hi, hx'_val]
      have hset := array_set_val_getElem state idx val i hi
      rw [hidx_val] at hset
      by_cases hi_eq : i = y.val + x.val
      · subst hi_eq
        have hdiv : (y.val + x.val) / 5 = y_step := by omega
        have hmod : (y.val + x.val) % 5 = x.val := by omega
        have hnot : ¬ (x.val + 1 ≤ x.val) := by omega
        simp only [hdiv, hmod, hnot, and_false, ite_false, ite_true, Nat.le_refl, and_self]
        change (state1.val[y.val + x.val]'(by rw [state1.property]; scalar_tac)).bv = _
        rw [hset]
        simp only [ite_true, val, u64_xor_bv, u64_and_bv, u64_not_bv]
        rw [harr x.val hxlt, harr ((x.val + 1) % 5) (Nat.mod_lt _ (by decide)),
            harr ((x.val + 2) % 5) (Nat.mod_lt _ (by decide))]
        simp only [Spec.Keccak.chi, hdiv]
        have hrow : y_step * 5 = 5 * y_step := by omega
        have hm1 : (y.val + x.val + 1) % 5 = (x.val + 1) % 5 := by omega
        have hm2 : (y.val + x.val + 2) % 5 = (x.val + 2) % 5 := by omega
        have hi2 : 5 * y_step + x.val = y.val + x.val := by omega
        simp only [hrow, hm1, hm2, hi2]
      · have hset' : state1.val[i]'(by rw [state1.property]; exact hi) =
            state.val[i]'(by rw [state.property]; exact hi) := by
          simpa [state1, hi_eq] using hset
        rw [hset']
        by_cases hcond : i / 5 = y_step ∧ x.val ≤ i % 5
        · have hge : x.val + 1 ≤ i % 5 := by omega
          simp [hcond, hge]
        · have hnot : ¬ (i / 5 = y_step ∧ x.val + 1 ≤ i % 5) := by omega
          simp only [hcond, hnot, ite_false]

private theorem loop3_copy_slice_ok
    (state : Aeneas.Std.Array Std.U64 25#usize)
    (array : Aeneas.Std.Array Std.U64 5#usize)
    (y : Std.Usize) (hy : y.val + 5 ≤ 25) :
    ∃ array1,
      (do
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut array)
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) state
            { start := y }
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
            { «end» := 5#usize }
        let s3 ←
          core.slice.Slice.copy_from_slice
            keccak.U64.Insts.KeccakBackendsSoftLaneSize.coremarkerCopyInst s s2
        ok (to_slice_mut_back s3)) = ok array1 ∧
      ∀ j (hj : j < 5),
        array1.val[j]'(by rw [array1.property]; exact hj) =
          state.val[y.val + j]'(by rw [state.property]; scalar_tac) := by
  have ⟨s1, hs1, hs1_val, hs1_len⟩ := spec_to_ok
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := y } (Array.to_slice state) (by simp [Array.to_slice, state.property]; omega))
  have hs1_len' : s1.length = 25 - y.val := by
    rw [hs1_len]; simp [Array.to_slice, Slice.length, state.property]
  have ⟨s2, hs2, hs2_val, hs2_len⟩ := spec_to_ok
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := 5#usize } s1 (by rw [hs1_len']; scalar_tac))
  have hs2_len' : s2.length = 5 := by
    simpa using hs2_len
  have ⟨s3, hs3, hs3_eq⟩ := spec_to_ok
    (core.slice.Slice.copy_from_slice.step_spec
      keccak.U64.Insts.KeccakBackendsSoftLaneSize.coremarkerCopyInst
      (Array.to_slice array) s2 (by simp [Array.to_slice, Slice.length, array.property, hs2_len']))
  refine ⟨(Array.to_slice_mut array).2 s3, ?_, ?_⟩
  · simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair]
    change (do
      let s1' ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := y } (Array.to_slice state)
      let s2' ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 5#usize } s1'
      let s3' ← core.slice.Slice.copy_from_slice
        keccak.U64.Insts.KeccakBackendsSoftLaneSize.coremarkerCopyInst
        (Array.to_slice array) s2'
      ok ((Array.to_slice_mut array).2 s3')) = ok ((Array.to_slice_mut array).2 s3)
    rw [hs1, bind_ok, hs2, bind_ok, hs3, bind_ok]
  · intro j hj
    have hs3_val : s3.val = s2.val := congrArg Slice.val hs3_eq
    have hback : ((Array.to_slice_mut array).2 s3).val = s2.val := by
      rw [← hs3_val]
      simp [Array.to_slice_mut, Array.from_slice, hs3_eq, hs2_len']
    have hslice : s2.val = (state.val.drop y.val).take 5 := by
      rw [hs2_val, hs1_val]
      simp [Array.to_slice, List.slice]
    simp only [hback, hslice, List.getElem_take, List.getElem_drop]

private theorem loop3_spec_aux :
    ∀ (rem : Nat) (k : Std.Usize)
      (b : Spec.Keccak.State)
      (state : Aeneas.Std.Array Std.U64 25#usize)
      (array : Aeneas.Std.Array Std.U64 5#usize),
      k.val ≤ 5 → rem = 5 - k.val →
      (∀ i (hi : i < 25),
        (state.val[i]'(by rw [state.property]; exact hi)).bv =
          if i / 5 < k.val then Spec.Keccak.chi b i else b[i]!) →
      ∃ state3,
        keccak.backends.soft.keccak_p_inline_loop0_loop3
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := k, «end» := 5#usize } state array = ok state3 ∧
        ∀ i (hi : i < 25),
          (state3.val[i]'(by rw [state3.property]; exact hi)).bv =
            Spec.Keccak.chi b i
  | 0, k, b, state, array, hk, hrem, hst => by
    have hk5 : k.val = 5 := by omega
    refine ⟨state, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0_loop3
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop3.body
      rw [range_next_none_ok k 5#usize (by scalar_tac)]; simp only [bind_ok, uncurry_apply_pair]
    · intro i hi
      rw [hst i hi]
      have : i / 5 < k.val := by omega
      simp [this]
  | rem + 1, k, b, state, array, hk, hrem, hst => by
    have hklt : k.val < 5 := by omega
    let y : Std.Usize := UScalar.ofNatCore (5 * k.val) (by scalar_tac)
    have hy_val : y.val = 5 * k.val := UScalar.ofNatCore_val_eq _
    have hy25 : y.val + 5 ≤ 25 := by omega
    have ⟨array1, hcopy, harr1⟩ := loop3_copy_slice_ok state array y hy25
    have harr1_b : ∀ j (hj : j < 5),
        (array1.val[j]'(by rw [array1.property]; exact hj)).bv = b[5 * k.val + j]! := by
      intro j hj
      rw [harr1 j hj]
      have hi : y.val + j < 25 := by omega
      rw [hst (y.val + j) hi]
      have hnot : ¬ ((5 * k.val + j) / 5 < k.val) := by omega
      simp [hy_val, hnot]
    have ⟨state1, hinner, hvals⟩ := loop3_loop0_spec_aux 5 0#usize b k.val array1 y state
      hklt hy_val (by decide) (by decide) harr1_b
    let k' : Std.Usize := UScalar.ofNatCore (k.val + 1) (by scalar_tac)
    have hk'_val : k'.val = k.val + 1 := UScalar.ofNatCore_val_eq _
    have ⟨state3, hout, hfinal⟩ := loop3_spec_aux rem k' b state1 array1
      (by omega) (by omega)
      (by
        intro i hi
        rw [hvals i hi, hk'_val]
        have h0le : (0#usize).val ≤ i % 5 := by scalar_tac
        simp only [h0le, and_true]
        by_cases hdiv : i / 5 = k.val
        · simp [hdiv]
        · simp only [hdiv, ite_false]
          rw [hst i hi]
          have hiff : (i / 5 < k.val) ↔ (i / 5 < k.val + 1) := by omega
          simp [hiff])
    have hbody :
        keccak.backends.soft.keccak_p_inline_loop0_loop3.body
          keccak.U64.Insts.KeccakBackendsSoftLaneSize
          { start := k, «end» := 5#usize } state array =
        ok (ControlFlow.cont ({ start := k', «end» := 5#usize }, state1, array1)) := by
      unfold keccak.backends.soft.keccak_p_inline_loop0_loop3.body
      rw [range_next_some_ok k 5#usize hklt]; simp only [bind_ok, uncurry_apply_pair]
      rw [usize_mul_ok 5#usize k (by scalar_tac), bind_ok]
      have hassoc :
          (do
            let array1 ←
              (do
                let (s, to_slice_mut_back) ← lift (Array.to_slice_mut array)
                let s1 ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) state
                    ({ start := y } : core.ops.range.RangeFrom Std.Usize)
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
                    ({ «end» := 5#usize } : core.ops.range.RangeTo Std.Usize)
                let s3 ←
                  core.slice.Slice.copy_from_slice
                    keccak.U64.Insts.KeccakBackendsSoftLaneSize.coremarkerCopyInst s s2
                ok (to_slice_mut_back s3))
            let state1 ←
              keccak.backends.soft.keccak_p_inline_loop0_loop3_loop0
                keccak.U64.Insts.KeccakBackendsSoftLaneSize
                { start := 0#usize, «end» := 5#usize } state array1 y
            ok (ControlFlow.cont (β := Aeneas.Std.Array Std.U64 25#usize) (({ start := k', «end» := 5#usize } : core.ops.range.Range Std.Usize), state1, array1))) =
          ok (ControlFlow.cont (β := Aeneas.Std.Array Std.U64 25#usize) (({ start := k', «end» := 5#usize } : core.ops.range.Range Std.Usize), state1, array1)) := by
        rw [hcopy, bind_ok, hinner, bind_ok]
      simpa [lift, Array.to_slice_mut, bind_assoc, bind_ok, uncurry_apply_pair] using hassoc
    refine ⟨state3, ?_, hfinal⟩
    unfold keccak.backends.soft.keccak_p_inline_loop0_loop3
    rw [loop]; dsimp only
    rw [hbody, bind_ok]; dsimp only
    exact hout

/-! ## Section 5: Single-round refinement (`keccak_p_inline_loop0.body`) -/

/-- One iteration of `keccak.backends.soft.keccak_p_inline_loop0.body` terminates
without panic and equals `Spec.Keccak.round`. -/
theorem soft_round_eq_spec
    (iter : core.slice.iter.Iter Std.U64)
    (state : Aeneas.Std.Array Std.U64 25#usize)
    (hlt : iter.i < iter.slice.len) :
    ∃ out,
      keccak.backends.soft.keccak_p_inline_loop0.body
        keccak.U64.Insts.KeccakBackendsSoftLaneSize iter state =
        ok (ControlFlow.cont ({ iter with i := iter.i + 1 }, out)) ∧
      toSpecState out = Spec.Keccak.round (toSpecState state) (iter.slice[iter.i]'hlt).bv := by
  let rc := iter.slice[iter.i]'hlt
  have hiter :
      core.slice.iter.IteratorSliceIter.next iter =
        ok (some rc, { iter with i := iter.i + 1 }) := by
    unfold core.slice.iter.IteratorSliceIter.next
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    simp [hlt', rc]
  have ⟨array1, hloop0, hpar⟩ := loop0_spec_aux 5 0#usize state (Array.repeat 5#usize 0#u64)
    (by decide) (by decide)
    (by intro j hj _; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, h => omega)
    (by intro j _ hj0; scalar_tac)
  have ⟨state1, hloop1, htheta⟩ := loop1_spec_aux 5 0#usize state state array1
    (by decide) (by decide) hpar
    (by intro i hi; simp [toSpecState_getElem! state i hi])
  let last := state1.val[1]'(by rw [state1.property]; decide)
  have ⟨state2, array2, hloop2, hrhoPi⟩ := loop2_spec_aux 24 0#usize state1 array1 last
    (by decide) (by decide)
  let b : Spec.Keccak.State := _root_.Array.ofFn (n := 25) fun j => Spec.Keccak.rhoPi (toSpecState state) j.val
  have hstate2_b : ∀ i (hi : i < 25),
      (state2.val[i]'(by rw [state2.property]; exact hi)).bv = b[i]! := by
    intro i hi
    have h1 := hrhoPi ⟨i, hi⟩
    have hlast_eq : last.bv =
        (fun m : Fin 25 => (state1.val[m.val]'(by rw [state1.property]; exact m.isLt)).bv) ⟨1, by decide⟩ := rfl
    rw [hlast_eq, rhoPiPure_at] at h1
    rw [h1]
    simp only [b]
    rw [getElem!_pos _ i (by simpa using hi), _root_.Array.getElem_ofFn]
    simp only [Spec.Keccak.rhoPi]
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.add_zero]
      rw [htheta 0 (by decide)]
      exact (bv_rotateLeft_zero _).symm
    · simp only [h0, ite_false]
      rw [htheta _ (by omega)]
  have ⟨state3, hloop3, hchi⟩ := loop3_spec_aux 5 0#usize b state2 array2
    (by decide) (by decide)
    (by intro i hi; simp [hstate2_b i hi])
  let out := state3.set 0#usize ((state3.val[0]'(by rw [state3.property]; decide)) ^^^ rc)
  refine ⟨out, ?_, ?_⟩
  · unfold keccak.backends.soft.keccak_p_inline_loop0.body
    rw [hiter]; simp only [bind_ok, uncurry_apply_pair]
    have hdef : core.default.DefaultU64.default = 0#u64 := rfl
    rw [hdef]
    rw [hloop0, bind_ok, hloop1, bind_ok]
    rw [array_index_usize_ok state1 1#usize (by decide), bind_ok]
    have h1u : (1#usize).val = 1 := by scalar_tac
    simp only [h1u]
    rw [hloop2]; simp only [bind_ok, uncurry_apply_pair]
    rw [hloop3, bind_ok]
    rw [array_index_mut_usize_ok state3 0#usize (by decide)]; simp only [bind_ok, uncurry_apply_pair]
    simp only [U64.Insts.CoreOpsBitBitXorAssignU64.bitxor_assign, bind_ok]
    have h0u : (0#usize).val = 0 := by scalar_tac
    simp only [h0u]; rfl
  · apply specState_ext25 _ _ (toSpecState_size out) (spec_round_size _ _)
    intro i hi
    rw [toSpecState_getElem! out i hi, spec_round_at _ _ i hi]
    have hset := array_set_val_getElem state3 0#usize ((state3.val[0]'(by rw [state3.property]; decide)) ^^^ rc) i hi
    have h0u : (0#usize).val = 0 := by scalar_tac
    rw [h0u] at hset
    change (out.val[i]'(by rw [out.property]; exact hi)).bv = _
    rw [hset]
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true]
      change (state3.val[0]'(by rw [state3.property]; decide)).bv ^^^ rc.bv = _
      rw [hchi 0 (by decide)]
    · simp only [h0, ite_false]
      rw [hchi i hi]

/-! ## Section 6: Full `keccak_p_inline`, `keccak_p`, `f1600`, and `Backend` refinement -/

private theorem soft_loop0_eq_spec_aux :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter Std.U64)
      (state : Aeneas.Std.Array Std.U64 25#usize),
      iter.i ≤ iter.slice.val.length →
      rem = iter.slice.val.length - iter.i →
      ∃ out,
        keccak.backends.soft.keccak_p_inline_loop0
          keccak.U64.Insts.KeccakBackendsSoftLaneSize iter state = ok out ∧
        toSpecState out =
          ((iter.slice.val.drop iter.i).map (·.bv)).foldl Spec.Keccak.round (toSpecState state)
  | 0, iter, state, hle, hrem => by
    have heq : iter.i = iter.slice.val.length := by omega
    refine ⟨state, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0
      rw [loop]; dsimp only
      unfold keccak.backends.soft.keccak_p_inline_loop0.body
      unfold core.slice.iter.IteratorSliceIter.next
      have hnot : ¬ (iter.i < iter.slice.val.length) := by omega
      simp [hnot, bind_ok, uncurry_apply_pair]
    · have hdrop : iter.slice.val.drop iter.i = [] := by
        rw [List.drop_eq_nil_iff]; omega
      simp [hdrop]
  | rem + 1, iter, state, hle, hrem => by
    have hlt_val : iter.i < iter.slice.val.length := by omega
    have hlt : iter.i < iter.slice.len := by simpa [Slice.len] using hlt_val
    have ⟨state1, hbody, hround⟩ := soft_round_eq_spec iter state hlt
    let iter1 : core.slice.iter.Iter Std.U64 := { iter with i := iter.i + 1 }
    have ⟨out, hout, hfold⟩ := soft_loop0_eq_spec_aux rem iter1 state1
      (by simp [iter1]; omega) (by simp [iter1]; omega)
    refine ⟨out, ?_, ?_⟩
    · unfold keccak.backends.soft.keccak_p_inline_loop0
      rw [loop]; dsimp only
      rw [hbody]; simp only [bind_ok]
      exact hout
    · rw [hfold, hround]
      have hdrop : iter.slice.val.drop iter.i =
          (iter.slice.val[iter.i]'hlt_val) :: iter.slice.val.drop (iter.i + 1) :=
        List.drop_eq_getElem_cons hlt_val
      rw [hdrop]
      simp only [iter1, List.map_cons, List.foldl_cons]
      rfl

/-- `keccak.backends.soft.keccak_p_inline` terminates without panic for any
`ROUNDS ≤ 24` and equals the last `ROUNDS` rounds of `Spec.Keccak.round`. -/
theorem soft_keccak_p_inline_eq_spec
    (ROUNDS : Std.Usize) (hR : ROUNDS.val ≤ 24)
    (state : Aeneas.Std.Array Std.U64 25#usize) :
    ∃ out,
      keccak.backends.soft.keccak_p_inline ROUNDS
        keccak.U64.Insts.KeccakBackendsSoftLaneSize state = ok out ∧
      toSpecState out =
        (Spec.Keccak.rc.toList.drop (24 - ROUNDS.val)).foldl Spec.Keccak.round (toSpecState state) := by
  have ⟨s, hs, hsval, hsspec⟩ := u64_laneSize_RC_eq_spec
  have hslen : s.length = 24 := by
    simp [Slice.length, hsval, keccak.consts.RC.property]
  have hsle : ROUNDS.val ≤ s.length := by omega
  have hlc : core.slice.Slice.last_chunk ROUNDS s =
      ok (some (Aeneas.Std.Array.from (s.val.drop (s.length - ROUNDS.val))
        (by simp [Slice.length] at *; omega))) := by
    unfold core.slice.Slice.last_chunk
    simp [hsle]
  have hslen_val : s.val.length = 24 := by simpa [Slice.length] using hslen
  let chunk : Aeneas.Std.Array Std.U64 ROUNDS :=
    Aeneas.Std.Array.from (s.val.drop (s.length - ROUNDS.val))
      (by simp [Slice.length, hslen_val] at *; omega)
  let iter0 : core.slice.iter.Iter Std.U64 :=
    ⟨Slice.from chunk.val (by scalar_tac), 0⟩
  have ⟨out, hloop, hspec⟩ := soft_loop0_eq_spec_aux ROUNDS.val iter0 state
    (by simp [iter0, chunk, hslen])
    (by simp [iter0, chunk, hslen]; omega)
  refine ⟨out, ?_, ?_⟩
  · unfold keccak.backends.soft.keccak_p_inline
    have hrc : keccak.backends.soft.LaneSize.RC keccak.U64.Insts.KeccakBackendsSoftLaneSize = ok s := hs
    rw [hrc, bind_ok]
    have hmass : massert (decide (ROUNDS ≤ Slice.len s)) = ok () := by
      have hle_s : ROUNDS ≤ Slice.len s := by
        show ROUNDS.val ≤ (Slice.len s).val
        simpa [Slice.len, Slice.length] using hsle
      simp [massert, hle_s]
    dsimp only
    rw [hmass, bind_ok, hlc, bind_ok]
    simp only [core.option.Option.expect, ofOption, bind_ok,
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact hloop
  · rw [hspec]
    have hrc_list : (s.val.map (·.bv)) = Spec.Keccak.rc.toList := by
      rw [← hsspec]
    simp only [iter0, List.drop_zero, Slice.from_val, chunk, Array.from_val, hslen]
    rw [List.map_drop, hrc_list]

/-- `keccak.backends.soft.keccak_p` terminates without panic for any `ROUNDS ≤ 24`
and equals the last `ROUNDS` rounds of `Spec.Keccak.round`. -/
theorem soft_keccak_p_eq_spec
    (ROUNDS : Std.Usize) (hR : ROUNDS.val ≤ 24)
    (state : Aeneas.Std.Array Std.U64 25#usize) :
    ∃ out,
      keccak.backends.soft.keccak_p ROUNDS
        keccak.U64.Insts.KeccakBackendsSoftLaneSize state = ok out ∧
      toSpecState out =
        (Spec.Keccak.rc.toList.drop (24 - ROUNDS.val)).foldl Spec.Keccak.round (toSpecState state) := by
  unfold keccak.backends.soft.keccak_p
  exact soft_keccak_p_inline_eq_spec ROUNDS hR state

/-- 24-round `keccak.backends.soft.keccak_p 24#usize` (Keccak-f[1600]) terminates
without panic and equals `Spec.Keccak.permute`. -/
theorem soft_f1600_eq_spec (state : Aeneas.Std.Array Std.U64 25#usize) :
    ∃ out,
      keccak.backends.soft.keccak_p 24#usize
        keccak.U64.Insts.KeccakBackendsSoftLaneSize state = ok out ∧
      toSpecState out = Spec.Keccak.permute (toSpecState state) := by
  have ⟨out, hok, heq⟩ := soft_keccak_p_eq_spec 24#usize (by decide) state
  refine ⟨out, hok, ?_⟩
  rw [heq]
  simp [Spec.Keccak.permute, _root_.Array.foldl_toList]

/-- Lane-by-lane Keccak-f[1600] refinement: every one of the 25 output lanes
matches `Spec.Keccak.permute`. -/
theorem soft_f1600_lanes_eq_spec (state : Aeneas.Std.Array Std.U64 25#usize) :
    ∃ out,
      keccak.backends.soft.keccak_p 24#usize
        keccak.U64.Insts.KeccakBackendsSoftLaneSize state = ok out ∧
      ∀ i (hi : i < 25),
        (out.val[i]'(by rw [out.property]; exact hi)).bv =
          (Spec.Keccak.permute (toSpecState state))[i]! := by
  have ⟨out, hok, heq⟩ := soft_f1600_eq_spec state
  refine ⟨out, hok, ?_⟩
  intro i hi
  rw [← toSpecState_getElem! out i hi, heq]

/-- `keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600`
terminates without panic for `ROUNDS ≤ 24` and returns a permutation refining
`Spec.Keccak`. -/
theorem soft_backend_get_p1600_eq_spec
    (ROUNDS : Std.Usize) (hR : ROUNDS.val ≤ 24)
    (state : Aeneas.Std.Array Std.U64 25#usize) :
    ∃ fn out,
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600 ROUNDS = ok fn ∧
      fn state = ok out ∧
      toSpecState out =
        (Spec.Keccak.rc.toList.drop (24 - ROUNDS.val)).foldl Spec.Keccak.round (toSpecState state) := by
  have ⟨out, hok, heq⟩ := soft_keccak_p_eq_spec ROUNDS hR state
  refine ⟨keccak.backends.soft.keccak_p ROUNDS keccak.U64.Insts.KeccakBackendsSoftLaneSize, out, ?_, hok, heq⟩
  rfl

/-- `keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_f1600`
terminates without panic and returns a permutation matching `Spec.Keccak.permute`
on every lane. -/
theorem soft_backend_get_f1600_eq_spec
    (state : Aeneas.Std.Array Std.U64 25#usize) :
    ∃ fn out,
      keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_f1600 = ok fn ∧
      fn state = ok out ∧
      toSpecState out = Spec.Keccak.permute (toSpecState state) := by
  have ⟨out, hok, heq⟩ := soft_f1600_eq_spec state
  refine ⟨keccak.backends.soft.keccak_p 24#usize keccak.U64.Insts.KeccakBackendsSoftLaneSize, out, ?_, hok, heq⟩
  simp [keccak.backends.soft.Backend.Insts.KeccakBackendsBackend.get_p1600]

end KeccakExtracted.Proofs
