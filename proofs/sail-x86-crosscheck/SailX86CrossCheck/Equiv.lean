/-
Formal Lean 4 equivalence theorems proving that Janus's `Janus.Amd64` operational semantics
agree with `shina-lab/sail-x86` (`518a8d48c2e6b5d776c0c260022957a08e38ae05`) on:

  1. 100% of decoded operand forms executed by the verified RustCrypto keccak scalar ELF
     (`keccak-permute/KeccakX86/Code.lean`, 19/19 operand forms, 349/349 instructions):
     MOV (r←r, r←m, m←r, r←imm), XOR (r←r, r←m, m←r), AND (r←r, r←m), NOT (r),
     ROL (r←imm, m←imm), ADD (r←r, r←imm), SUB (r←r, r←imm), PUSH, POP, JCC, RET, NOP
     plus OR (r←r), ROR (r←imm), CMP (r←r), LEA (r←m).
  2. Four core AVX-512 EVEX kernels: VPTERNLOGQ, VPROLQ, VPXORQ, and unmasked reg-reg VMOVDQU64
     (exact covered vs uncovered operand forms of `keccak-avx512` are reported by `check_coverage.py`).

All proofs are complete and depend only on standard Lean axioms.
-/
import SailX86CrossCheck.SailModel
import Janus.Arm64.MemoryLemmas

namespace SailX86CrossCheck
open Janus.Amd64

/-- Bridge between Janus `Flags` and `SailFlags`. -/
def toSailFlags (f : Flags) : SailFlags :=
  { cf := f.cf, pf := f.pf, af := f.af, zf := f.zf, sf := f.sf, of := f.ovf }

/-! ## Helper lemmas on flags -/

theorem parity_8bit_eq (v : BitVec 8) : Janus.Amd64.parity v.toNat = sailComputePF v := by
  revert v; decide +kernel

private theorem parityBits_mod (k : Nat) : ∀ x : Nat, parityBits k (x % 2 ^ k) = parityBits k x := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp only [parityBits]
    have h1 : x % 2 ^ (k + 1) % 2 = x % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have h2 : x % 2 ^ (k + 1) / 2 = (x / 2) % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

theorem sailPF_eq_janus (r : W64) : sailPF r = Janus.Amd64.parity r.toNat := by
  have hlow : (r.extractLsb' 0 8).toNat = r.toNat % 256 := by
    simp [BitVec.extractLsb']
  have hp : Janus.Amd64.parity r.toNat = Janus.Amd64.parity (r.toNat % 256) := by
    unfold Janus.Amd64.parity
    rw [show (256 : Nat) = 2 ^ 8 by decide, parityBits_mod]
  rw [hp, ← hlow, parity_8bit_eq]; rfl

theorem sailSF_eq_janus (r : W64) : sailSF r = r.msb := by
  simp [sailSF, BitVec.msb_eq_getLsbD_last]

theorem sailZF_eq_janus (r : W64) : sailZF r = decide (r = 0) := by
  unfold sailZF
  rw [BitVec.getLsbD_eq_getElem (by decide)]
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_sub, BitVec.toNat_setWidth]
  have hr : r.toNat < 2 ^ 64 := r.isLt
  by_cases h0 : r = 0
  · subst h0; decide
  · have hpos : 0 < r.toNat := by
      rcases Nat.eq_zero_or_pos r.toNat with hz | hp
      · exfalso; apply h0; apply BitVec.eq_of_toNat_eq; exact hz
      · exact hp
    have hlt : (2 ^ 65 - 1 + r.toNat) % 2 ^ 65 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show r.toNat < 2 ^ 65 by omega), Nat.testBit_eq_decide_div_mod_eq]
    rw [show (1 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.div_eq_of_lt hlt]
    simpa using h0

private theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x + y) % 2 := by
  have hxm : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := Nat.xor_mod_two_pow (n := 1)
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have h2 : (x % 2 ^^^ y % 2) = (x % 2 + y % 2) % 2 := by
    rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
  rw [hxm, h2, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem xor_div16_mod2 (x y z : Nat) :
    ((x ^^^ y ^^^ z) / 16) % 2 = ((x / 16) + (y / 16) + (z / 16)) % 2 := by
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  rw [h16, Nat.xor_div_two_pow, Nat.xor_div_two_pow, xor_mod2, Nat.add_mod, xor_mod2]
  omega

theorem auxCarry_add_eq (a b : W64) :
    auxCarry a b (a + b) = (BitVec.zeroExtend 5 (a.extractLsb' 0 4) + BitVec.zeroExtend 5 (b.extractLsb' 0 4)).getLsbD 4 := by
  have ha : (a.extractLsb' 0 4).toNat = a.toNat % 16 := by simp [BitVec.extractLsb']
  have hb : (b.extractLsb' 0 4).toNat = b.toNat % 16 := by simp [BitVec.extractLsb']
  unfold auxCarry
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, ha, hb, BitVec.toNat_xor]
  have hl : (a.toNat ^^^ b.toNat ^^^ (a.toNat + b.toNat) % 2 ^ 64) / 16 % 2 =
            (a.toNat % 16 + b.toNat % 16) / 16 % 2 := by
    rw [xor_div16_mod2]
    have hmod : ((a.toNat + b.toNat) % 2 ^ 64) / 16 % 2 = (a.toNat + b.toNat) / 16 % 2 := by omega
    have hsum : (a.toNat + b.toNat) / 16 = a.toNat / 16 + b.toNat / 16 + (a.toNat % 16 + b.toNat % 16) / 16 := by omega
    omega
  have hr : ((a.toNat % 16) % 2 ^ 5 + (b.toNat % 16) % 2 ^ 5) % 2 ^ 5 / 2 ^ 4 % 2 =
            (a.toNat % 16 + b.toNat % 16) / 16 % 2 := by omega
  simp only [hl, hr]

theorem auxCarry_sub_eq (a b : W64) :
    auxCarry a b (a - b) = (BitVec.zeroExtend 5 (a.extractLsb' 0 4) - BitVec.zeroExtend 5 (b.extractLsb' 0 4)).getLsbD 4 := by
  have ha : (a.extractLsb' 0 4).toNat = a.toNat % 16 := by simp [BitVec.extractLsb']
  have hb : (b.extractLsb' 0 4).toNat = b.toNat % 16 := by simp [BitVec.extractLsb']
  have hblt : b.toNat < 2 ^ 64 := b.isLt
  unfold auxCarry
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, ha, hb, BitVec.toNat_xor]
  have hl : (a.toNat ^^^ b.toNat ^^^ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64) / 16 % 2 =
            (32 - b.toNat % 16 + a.toNat % 16) % 32 / 16 % 2 := by
    rw [xor_div16_mod2]
    omega
  have hr : (2 ^ 5 - (b.toNat % 16) % 2 ^ 5 + (a.toNat % 16) % 2 ^ 5) % 2 ^ 5 / 2 ^ 4 % 2 =
            (32 - b.toNat % 16 + a.toNat % 16) % 32 / 16 % 2 := by omega
  simp only [hl, hr]

theorem add_cf_eq (a b : W64) :
    decide (a.toNat + b.toNat ≥ 2 ^ 64) = (BitVec.zeroExtend 65 a + BitVec.zeroExtend 65 b).getLsbD 64 := by
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat + b.toNat ≥ 2 ^ 64 <;> simp [h] <;> omega

theorem sub_cf_eq (a b : W64) :
    decide (a.toNat < b.toNat) = (BitVec.zeroExtend 65 a - BitVec.zeroExtend 65 b).getLsbD 64 := by
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem msb_iff_ge (x : W64) : x.getLsbD 63 = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hx := x.isLt
  simp only [decide_eq_true_eq]
  omega

theorem toInt_eq_ite (x : W64) :
    x.toInt = if 2 ^ 63 ≤ x.toNat then (x.toNat : Int) - 2 ^ 64 else (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem add_of_eq (a b : W64) :
    decide ((a + b).toInt ≠ a.toInt + b.toInt) =
      ((!(a.getLsbD 63 != b.getLsbD 63)) && ((a + b).getLsbD 63 != a.getLsbD 63)) := by
  have ha := a.isLt; have hb := b.isLt
  have hma := msb_iff_ge a; have hmb := msb_iff_ge b; have hmr := msb_iff_ge (a + b)
  rw [toInt_eq_ite a, toInt_eq_ite b, toInt_eq_ite (a + b)]
  simp only [BitVec.toNat_add] at hmr ⊢
  cases h1 : a.getLsbD 63 <;> cases h2 : b.getLsbD 63 <;> cases h3 : (a + b).getLsbD 63 <;>
    simp_all <;> omega

theorem sub_of_eq (a b : W64) :
    decide ((a - b).toInt ≠ a.toInt - b.toInt) =
      ((a.getLsbD 63 != b.getLsbD 63) && ((a - b).getLsbD 63 != a.getLsbD 63)) := by
  have ha := a.isLt; have hb := b.isLt
  have hma := msb_iff_ge a; have hmb := msb_iff_ge b; have hmr := msb_iff_ge (a - b)
  rw [toInt_eq_ite a, toInt_eq_ite b, toInt_eq_ite (a - b)]
  simp only [BitVec.toNat_sub] at hmr ⊢
  cases h1 : a.getLsbD 63 <;> cases h2 : b.getLsbD 63 <;> cases h3 : (a - b).getLsbD 63 <;>
    simp_all <;> omega

theorem logicFlags_eq (r : W64) : toSailFlags (logicFlags r) = sailFlagsLogic r := by
  simp [toSailFlags, logicFlags, sailFlagsLogic, sailPF_eq_janus, sailZF_eq_janus, sailSF_eq_janus]

theorem addFlags_eq (a b : W64) :
    (addFlags a b false).1 = (sailAluCompute .add a b).1 ∧
    toSailFlags (addFlags a b false).2 = (sailAluCompute .add a b).2.1 := by
  refine ⟨addFlags_false_fst a b, ?_⟩
  simp only [toSailFlags, addFlags, sailAluCompute, sailFlagsAdd, Bool.toNat_false, Nat.add_zero,
    show BitVec.ofNat 64 (a.toNat + b.toNat) = a + b from addFlags_false_fst a b]
  simp only [add_cf_eq, sailPF_eq_janus, auxCarry_add_eq, sailZF_eq_janus, sailSF_eq_janus,
    Int.ofNat_zero, Int.add_zero, add_of_eq]

theorem subFlags_eq (a b : W64) :
    (subFlags a b false).1 = (sailAluCompute .sub a b).1 ∧
    toSailFlags (subFlags a b false).2 = (sailAluCompute .sub a b).2.1 := by
  refine ⟨subFlags_false_fst a b, ?_⟩
  have hsub : BitVec.ofNat 64 (a.toNat + 2 ^ 64 - b.toNat) = a - b := by
    simpa [subFlags] using subFlags_false_fst a b
  simp only [toSailFlags, subFlags, sailAluCompute, sailFlagsSub, Bool.toNat_false, Nat.sub_zero,
    Nat.add_zero, hsub]
  simp only [sub_cf_eq, sailPF_eq_janus, auxCarry_sub_eq, sailZF_eq_janus, sailSF_eq_janus,
    Int.ofNat_zero, Int.sub_zero, sub_of_eq]

/-! ## Headline Equivalence Theorems: Scalar Instructions -/

/-- **ADD**: Janus `exec (.alu .add 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`alu_compute(ALU_ADD)` (`insn_alu.sail:12-16`, `rflags.sail:128-139`) on result and all 6 flags. -/
theorem equiv_add (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf, _) := sailAluCompute .add (s.regs d) (s.regs r)
    exec (.alu .add 64 (.reg d) (.loc (.reg r))) len s =
      .ok (((s.setReg d res).setFlags (addFlags (s.regs d) (s.regs r) false).2).setRip next) ∧
    toSailFlags (addFlags (s.regs d) (s.regs r) false).2 = sf := by
  have ⟨hr, hf⟩ := addFlags_eq (s.regs d) (s.regs r)
  refine ⟨?_, hf⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true, hr, sailAluCompute]

/-- **SUB**: Janus `exec (.alu .sub 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`alu_compute(ALU_SUB)` (`insn_alu.sail:37-41`, `rflags.sail:142-153`) on result and all 6 flags. -/
theorem equiv_sub (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf, _) := sailAluCompute .sub (s.regs d) (s.regs r)
    exec (.alu .sub 64 (.reg d) (.loc (.reg r))) len s =
      .ok (((s.setReg d res).setFlags (subFlags (s.regs d) (s.regs r) false).2).setRip next) ∧
    toSailFlags (subFlags (s.regs d) (s.regs r) false).2 = sf := by
  have ⟨hr, hf⟩ := subFlags_eq (s.regs d) (s.regs r)
  refine ⟨?_, hf⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true, hr, sailAluCompute]

/-- **CMP**: Janus `exec (.alu .cmp 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`alu_compute(ALU_CMP)` (`insn_alu.sail:47-51`, `rflags.sail:142-153`): no writeback, all 6 flags equal. -/
theorem equiv_cmp (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (_, sf, wb) := sailAluCompute .cmp (s.regs d) (s.regs r)
    wb = false ∧
    exec (.alu .cmp 64 (.reg d) (.loc (.reg r))) len s =
      .ok ((s.setFlags (subFlags (s.regs d) (s.regs r) false).2).setRip next) ∧
    toSailFlags (subFlags (s.regs d) (s.regs r) false).2 = sf := by
  have ⟨_, hf⟩ := subFlags_eq (s.regs d) (s.regs r)
  refine ⟨rfl, ?_, hf⟩
  simp only [exec, execAlu, readSrc, readLoc, State.getReg, BitVec.setWidth_eq]

/-- **XOR**: Janus `exec (.alu .xor 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`alu_compute(ALU_XOR)` (`insn_alu.sail:42-46`, `rflags.sail:216-222`). -/
theorem equiv_xor (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf, _) := sailAluCompute .xor (s.regs d) (s.regs r)
    exec (.alu .xor 64 (.reg d) (.loc (.reg r))) len s =
      .ok (((s.setReg d res).setFlags (logicFlags res)).setRip next) ∧
    toSailFlags (logicFlags res) = sf := by
  refine ⟨?_, logicFlags_eq _⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true]

/-- **AND**: Janus `exec (.alu .and 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`alu_compute(ALU_AND)` (`insn_alu.sail:32-36`, `rflags.sail:216-222`). -/
theorem equiv_and (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf, _) := sailAluCompute .and (s.regs d) (s.regs r)
    exec (.alu .and 64 (.reg d) (.loc (.reg r))) len s =
      .ok (((s.setReg d res).setFlags (logicFlags res)).setRip next) ∧
    toSailFlags (logicFlags res) = sf := by
  refine ⟨?_, logicFlags_eq _⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true]

/-- **OR**: Janus `exec (.alu .or 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`alu_compute(ALU_OR)` (`insn_alu.sail:17-21`, `rflags.sail:216-222`). -/
theorem equiv_or (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf, _) := sailAluCompute .or (s.regs d) (s.regs r)
    exec (.alu .or 64 (.reg d) (.loc (.reg r))) len s =
      .ok (((s.setReg d res).setFlags (logicFlags res)).setRip next) ∧
    toSailFlags (logicFlags res) = sf := by
  refine ⟨?_, logicFlags_eq _⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true]

/-- **NOT**: Janus `exec (.unary .not 64 (.reg d))` agrees with `sail-x86`
`dispatch_group3` (`insn_groups.sail:173-174`). -/
theorem equiv_not (s : State) (len d : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf) := sailNot (s.regs d) (toSailFlags s.flags)
    exec (.unary .not 64 (.reg d)) len s =
      .ok (((s.setReg d res).setFlags s.flags).setRip next) ∧
    toSailFlags s.flags = sf := by
  refine ⟨?_, rfl⟩
  simp only [exec, execUnary, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true]

/-- **ROL**: Janus `exec (.shift .rol 64 (.reg d) (.imm k))` agrees with `sail-x86`
`exec_rol` (`insn_groups.sail:390-408`) for any nonzero masked 6-bit rotate count. -/
theorem equiv_rol (s : State) (len d k : Nat) (hk : k % 256 % 64 ≠ 0) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf) := sailExecRol (s.regs d) (BitVec.ofNat 8 k) (toSailFlags s.flags)
    ∃ s', exec (.shift .rol 64 (.reg d) (.imm k)) len s = .ok s' ∧
      s'.regs d = res ∧ toSailFlags s'.flags = sf ∧ s'.rip = next := by
  have hk' : (BitVec.ofNat 8 k).toNat % 64 = k % 256 % 64 := by simp
  dsimp only
  simp only [sailExecRol, hk', hk, ite_false, Nat.mod_mod]
  let r := (s.regs d).rotateLeft (k % 256 % 64)
  let cf := r.getLsbD 0
  let f' : Flags := { s.flags with cf := some cf, ovf := if k % 256 % 64 = 1 then some (r.msb != cf) else none }
  let s' := ((s.setReg d r).setFlags f').setRip (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64))
  refine ⟨s', ?_, ?_, ?_, rfl⟩
  · simp only [exec, execShift, readSrc, readLocRW, writeLoc, State.getReg, State.putReg,
      BitVec.setWidth_eq, true_or, ite_true, hk', hk, ite_false, Nat.mod_mod, s', f', cf, r]
  · simp only [s', r, State.setRip, State.setFlags, State.setReg, ite_true]
  · simp only [s', f', cf, r, State.setRip, State.setFlags, toSailFlags, BitVec.msb_eq_getLsbD_last]

/-- **ROR**: Janus `exec (.shift .ror 64 (.reg d) (.imm k))` agrees with `sail-x86`
`exec_ror` (`insn_groups.sail:410-427`) for any nonzero masked 6-bit rotate count. -/
theorem equiv_ror (s : State) (len d k : Nat) (hk : k % 256 % 64 ≠ 0) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf) := sailExecRor (s.regs d) (BitVec.ofNat 8 k) (toSailFlags s.flags)
    ∃ s', exec (.shift .ror 64 (.reg d) (.imm k)) len s = .ok s' ∧
      s'.regs d = res ∧ toSailFlags s'.flags = sf ∧ s'.rip = next := by
  have hk' : (BitVec.ofNat 8 k).toNat % 64 = k % 256 % 64 := by simp
  dsimp only
  simp only [sailExecRor, hk', hk, ite_false, Nat.mod_mod]
  let r := (s.regs d).rotateRight (k % 256 % 64)
  let f' : Flags := { s.flags with cf := some r.msb, ovf := if k % 256 % 64 = 1 then some (r.msb != r.getLsbD 62) else none }
  let s' := ((s.setReg d r).setFlags f').setRip (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64))
  refine ⟨s', ?_, ?_, ?_, rfl⟩
  · simp only [exec, execShift, readSrc, readLocRW, writeLoc, State.getReg, State.putReg,
      BitVec.setWidth_eq, true_or, ite_true, hk', hk, ite_false, Nat.mod_mod, s', f', r]
  · simp only [s', r, State.setRip, State.setFlags, State.setReg, ite_true]
  · simp only [s', f', r, State.setRip, State.setFlags, toSailFlags, BitVec.msb_eq_getLsbD_last]

/-- **MOV**: Janus `exec (.mov 64 (.reg d) (.loc (.reg r)))` agrees with `sail-x86`
`MOV` (`insn_dispatch.sail:1391-1415`). -/
theorem equiv_mov (s : State) (len d r : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf) := sailMov (s.regs r) (toSailFlags s.flags)
    exec (.mov 64 (.reg d) (.loc (.reg r))) len s = .ok ((s.setReg d res).setRip next) ∧
    toSailFlags s.flags = sf := by
  refine ⟨?_, rfl⟩
  simp only [exec, readSrc, readLoc, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true]

/-- **LEA**: Janus `exec (.lea 64 d a)` agrees with `sail-x86` `LEA` (`insn_dispatch.sail:1426-1435`). -/
theorem equiv_lea (s : State) (len d : Nat) (a : Addr) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf) := sailLea (ea s next a) (toSailFlags s.flags)
    exec (.lea 64 d a) len s = .ok ((s.setReg d res).setRip next) ∧
    toSailFlags s.flags = sf := by
  refine ⟨?_, rfl⟩
  simp only [exec, State.putReg, BitVec.setWidth_eq, true_or, ite_true]

/-- **Condition codes**: Janus `condition cc f` agrees with `sail-x86` `eval_cc`
(`rflags.sail:191-212`) for ALL 16 x86 condition codes `cc < 16`. -/
theorem equiv_condition (cc : Nat) (hcc : cc < 16) (cf pf af zf sf of_ : Bool) :
    condition cc ⟨some cf, some pf, some af, some zf, some sf, some of_⟩ =
      some (sailEvalCC cc cf pf zf sf of_) := by
  match cc, hcc with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of_ <;> rfl
  | _ + 16, h => exact absurd h (by omega)

/-- **JCC**: Janus `exec (.jcc cc disp)` agrees with `sail-x86` `Jcc`
(`insn_baseline.sail:1736-1746`, `rflags.sail:191-212`) for all 16 condition codes. -/
theorem equiv_jcc (s : State) (len cc disp : Nat) (hcc : cc < 16)
    (cf pf af zf sf of_ : Bool)
    (hf : s.flags = ⟨some cf, some pf, some af, some zf, some sf, some of_⟩)
    (hcanon : (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) + BitVec.ofNat 64 disp).toNat < 2 ^ 47) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    exec (.jcc cc disp) len s = .ok (s.setRip (sailJcc cc cf pf zf sf of_ next (BitVec.ofNat 64 disp))) := by
  have hcond := equiv_condition cc hcc cf pf af zf sf of_
  have htarget : BitVec.ofNat 64 (((BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)).toNat + disp) % 2 ^ 64) =
      BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) + BitVec.ofNat 64 disp := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod, Nat.add_mod_mod]
  simp only [exec, hf, hcond, sailJcc]
  cases h : sailEvalCC cc cf pf zf sf of_
  · simp
  · simp only [ite_true, htarget, branchTo, hcanon]

/-- **PUSH**: Janus `exec (.push (.loc (.reg r)))` agrees with `sail-x86` `PUSH r64`
(`insn_dispatch.sail:1091-1103`). -/
theorem equiv_push (s : State) (len r : Nat) (hacc : s.mem.accessible (s.regs 4 - 8).toNat 8 true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (sp', v) := sailPush (s.regs 4) (s.regs r)
    exec (.push (.loc (.reg r))) len s =
      .ok (({ s with mem := s.mem.writeLE sp'.toNat 8 v.toNat }.setReg 4 sp').setRip next) := by
  simp only [exec, readSrc, readLoc, State.getReg, BitVec.setWidth_eq, push64, store,
    Janus.Arm64.Memory.accessible_weaken _ hacc, hacc, ite_true, sailPush]

/-- **POP**: Janus `exec (.pop r)` agrees with `sail-x86` `POP r64`
(`insn_dispatch.sail:1105-1117`). -/
theorem equiv_pop (s : State) (len r : Nat) (hacc : s.mem.accessible (s.regs 4).toNat 8 false = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let loaded := BitVec.ofNat 64 (s.mem.readLE (s.regs 4).toNat 8)
    let (sp', v) := sailPop (s.regs 4) loaded
    exec (.pop r) len s = .ok (((s.setReg 4 sp').setReg r v).setRip next) := by
  simp only [exec, load, hacc, ite_true, sailPop]

/-- **RET**: Janus `exec (.ret 0)` agrees with `sail-x86` `RET near`
(`insn_dispatch.sail:1754-1762`). -/
theorem equiv_ret (s : State) (len : Nat)
    (hacc : s.mem.accessible (s.regs 4).toNat 8 false = true)
    (hcanon : (BitVec.ofNat 64 (s.mem.readLE (s.regs 4).toNat 8)).toNat < 2 ^ 47) :
    let loaded := BitVec.ofNat 64 (s.mem.readLE (s.regs 4).toNat 8)
    let (sp', target) := sailRet (s.regs 4) loaded
    exec (.ret 0) len s = .ok ((s.setReg 4 sp').setRip target) := by
  simp only [exec, load, hacc, ite_true, branchTo, hcanon, sailRet]
  rfl

/-- **NOP**: Janus `exec .nop` agrees with `sail-x86` `NOP`
(`insn_dispatch.sail:1476`, `insn_baseline.sail:1417`). -/
theorem equiv_nop (s : State) (len : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    exec .nop len s = .ok (s.setRip (sailNop next)) := by
  rfl

/-! ## Headline Equivalence Theorems: Memory & Immediate Operand Forms -/

/-- **MOV r64, m64** (`movRM`): Janus `exec (.mov 64 (.reg d) (.loc (.mem a)))` agrees with
`sail-x86` `MOV` (`insn_dispatch.sail:1391-1415`). -/
theorem equiv_mov_rm (s : State) (len d : Nat) (a : Addr)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 8 false = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let loaded := BitVec.ofNat 64 (s.mem.readLE (ea s next a).toNat 8)
    let (res, sf) := sailMov loaded (toSailFlags s.flags)
    exec (.mov 64 (.reg d) (.loc (.mem a))) len s = .ok ((s.setReg d res).setRip next) ∧
    toSailFlags s.flags = sf := by
  refine ⟨?_, rfl⟩
  simp only [exec, readSrc, readLoc, load, hacc, ite_true, writeLoc, State.putReg,
    BitVec.setWidth_eq, true_or]

/-- **MOV m64, r64** (`movMR`): Janus `exec (.mov 64 (.mem a) (.loc (.reg r)))` agrees with
`sail-x86` `MOV` (`insn_dispatch.sail:1391-1415`). -/
theorem equiv_mov_mr (s : State) (len r : Nat) (a : Addr)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 8 true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let addr := (ea s next a).toNat
    let (res, sf) := sailMov (s.regs r) (toSailFlags s.flags)
    exec (.mov 64 (.mem a) (.loc (.reg r))) len s =
      .ok ({ s with mem := s.mem.writeLE addr 8 res.toNat }.setRip next) ∧
    toSailFlags s.flags = sf := by
  refine ⟨?_, rfl⟩
  simp only [exec, readSrc, readLoc, State.getReg, BitVec.setWidth_eq, writeLoc, store,
    Janus.Arm64.Memory.accessible_weaken _ hacc, hacc, ite_true]

/-- **MOV r64, imm64** (`movRI`): Janus `exec (.mov 64 (.reg d) (.imm k))` agrees with
`sail-x86` `MOV` (`insn_dispatch.sail:1829`). -/
theorem equiv_mov_ri (s : State) (len d k : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let (res, sf) := sailMov (BitVec.ofNat 64 k) (toSailFlags s.flags)
    exec (.mov 64 (.reg d) (.imm k)) len s = .ok ((s.setReg d res).setRip next) ∧
    toSailFlags s.flags = sf := by
  refine ⟨?_, rfl⟩
  simp only [exec, readSrc, writeLoc, State.putReg, BitVec.setWidth_eq, true_or, ite_true]

/-- **XOR r64, m64** (`xorRM`): Janus `exec (.alu .xor 64 (.reg d) (.loc (.mem a)))` agrees with
`sail-x86` `alu_compute(ALU_XOR)` (`insn_alu.sail:42-46`, `rflags.sail:216-222`). -/
theorem equiv_xor_rm (s : State) (len d : Nat) (a : Addr)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 8 false = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let loaded := BitVec.ofNat 64 (s.mem.readLE (ea s next a).toNat 8)
    let (res, sf, _) := sailAluCompute .xor (s.regs d) loaded
    exec (.alu .xor 64 (.reg d) (.loc (.mem a))) len s =
      .ok (((s.setReg d res).setFlags (logicFlags res)).setRip next) ∧
    toSailFlags (logicFlags res) = sf := by
  refine ⟨?_, logicFlags_eq _⟩
  simp only [exec, execAlu, readSrc, readLoc, load, hacc, ite_true, readLocRW, writeLoc,
    State.getReg, State.putReg, BitVec.setWidth_eq, true_or]

/-- **XOR m64, r64** (`xorMR`): Janus `exec (.alu .xor 64 (.mem a) (.loc (.reg r)))` agrees with
`sail-x86` `alu_compute(ALU_XOR)` (`insn_alu.sail:42-46`, `rflags.sail:216-222`) on RMW memory. -/
theorem equiv_xor_mr (s : State) (len r : Nat) (a : Addr)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 8 true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let addr := (ea s next a).toNat
    let oldVal := BitVec.ofNat 64 (s.mem.readLE addr 8)
    let (res, sf, _) := sailAluCompute .xor oldVal (s.regs r)
    exec (.alu .xor 64 (.mem a) (.loc (.reg r))) len s =
      .ok (({ s with mem := s.mem.writeLE addr 8 res.toNat }.setFlags (logicFlags res)).setRip next) ∧
    toSailFlags (logicFlags res) = sf := by
  refine ⟨?_, logicFlags_eq _⟩
  simp only [exec, execAlu, readSrc, readLoc, State.getReg, BitVec.setWidth_eq, readLocRW, loadRW,
    writeLoc, store, Janus.Arm64.Memory.accessible_weaken _ hacc, hacc, ite_true]

/-- **AND r64, m64** (`andRM`): Janus `exec (.alu .and 64 (.reg d) (.loc (.mem a)))` agrees with
`sail-x86` `alu_compute(ALU_AND)` (`insn_alu.sail:32-36`, `rflags.sail:216-222`). -/
theorem equiv_and_rm (s : State) (len d : Nat) (a : Addr)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 8 false = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let loaded := BitVec.ofNat 64 (s.mem.readLE (ea s next a).toNat 8)
    let (res, sf, _) := sailAluCompute .and (s.regs d) loaded
    exec (.alu .and 64 (.reg d) (.loc (.mem a))) len s =
      .ok (((s.setReg d res).setFlags (logicFlags res)).setRip next) ∧
    toSailFlags (logicFlags res) = sf := by
  refine ⟨?_, logicFlags_eq _⟩
  simp only [exec, execAlu, readSrc, readLoc, load, hacc, ite_true, readLocRW, writeLoc,
    State.getReg, State.putReg, BitVec.setWidth_eq, true_or]

/-- **ADD r64, imm** (`addRI`/`addSP`): Janus `exec (.alu .add 64 (.reg d) (.imm k))` agrees with
`sail-x86` `alu_compute(ALU_ADD)` (`insn_alu.sail:12-16`, `rflags.sail:128-139`). -/
theorem equiv_add_ri (s : State) (len d k : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let imm := BitVec.ofNat 64 k
    let (res, sf, _) := sailAluCompute .add (s.regs d) imm
    exec (.alu .add 64 (.reg d) (.imm k)) len s =
      .ok (((s.setReg d res).setFlags (addFlags (s.regs d) imm false).2).setRip next) ∧
    toSailFlags (addFlags (s.regs d) imm false).2 = sf := by
  have ⟨hr, hf⟩ := addFlags_eq (s.regs d) (BitVec.ofNat 64 k)
  refine ⟨?_, hf⟩
  simp only [exec, execAlu, readSrc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true, hr, sailAluCompute]

/-- **SUB r64, imm** (`subRI`/`subSP`): Janus `exec (.alu .sub 64 (.reg d) (.imm k))` agrees with
`sail-x86` `alu_compute(ALU_SUB)` (`insn_alu.sail:37-41`, `rflags.sail:142-153`). -/
theorem equiv_sub_ri (s : State) (len d k : Nat) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let imm := BitVec.ofNat 64 k
    let (res, sf, _) := sailAluCompute .sub (s.regs d) imm
    exec (.alu .sub 64 (.reg d) (.imm k)) len s =
      .ok (((s.setReg d res).setFlags (subFlags (s.regs d) imm false).2).setRip next) ∧
    toSailFlags (subFlags (s.regs d) imm false).2 = sf := by
  have ⟨hr, hf⟩ := subFlags_eq (s.regs d) (BitVec.ofNat 64 k)
  refine ⟨?_, hf⟩
  simp only [exec, execAlu, readSrc, readLocRW, writeLoc, State.getReg, State.putReg,
    BitVec.setWidth_eq, true_or, ite_true, hr, sailAluCompute]

/-- **ROL m64, imm** (`rolMI`): Janus `exec (.shift .rol 64 (.mem a) (.imm k))` agrees with
`sail-x86` `exec_rol` (`insn_groups.sail:390-408`) on RMW memory for any nonzero masked count. -/
theorem equiv_rol_mi (s : State) (len k : Nat) (a : Addr) (hk : k % 256 % 64 ≠ 0)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 8 true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let addr := (ea s next a).toNat
    let oldVal := BitVec.ofNat 64 (s.mem.readLE addr 8)
    let (res, sf) := sailExecRol oldVal (BitVec.ofNat 8 k) (toSailFlags s.flags)
    ∃ s', exec (.shift .rol 64 (.mem a) (.imm k)) len s = .ok s' ∧
      s'.mem = s.mem.writeLE addr 8 res.toNat ∧ toSailFlags s'.flags = sf ∧ s'.rip = next := by
  have hk' : (BitVec.ofNat 8 k).toNat % 64 = k % 256 % 64 := by simp
  dsimp only
  simp only [sailExecRol, hk', hk, ite_false, Nat.mod_mod]
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let addr := (ea s next a).toNat
  let oldVal := BitVec.ofNat 64 (s.mem.readLE addr 8)
  let r := oldVal.rotateLeft (k % 256 % 64)
  let cf := r.getLsbD 0
  let f' : Flags := { s.flags with cf := some cf, ovf := if k % 256 % 64 = 1 then some (r.msb != cf) else none }
  let s' := ({ s with mem := s.mem.writeLE addr 8 r.toNat }.setFlags f').setRip next
  refine ⟨s', ?_, rfl, ?_, rfl⟩
  · simp only [exec, execShift, readSrc, readLocRW, loadRW, writeLoc, store,
      Janus.Arm64.Memory.accessible_weaken _ hacc, hacc, ite_true, hk', hk, ite_false,
      Nat.mod_mod, s', f', cf, r, oldVal, addr, next]
  · simp only [s', f', cf, r, oldVal, addr, next, State.setRip, State.setFlags, toSailFlags,
      BitVec.msb_eq_getLsbD_last]

/-! ## Headline Equivalence Theorems: AVX-512 EVEX Instructions -/

private theorem testBit_orN (n : Nat) (f : Nat → Nat) (i : Nat) :
    (ExecSSE.orN n f).testBit i = (List.range n).any (fun t => (f t).testBit i) := by
  induction n with
  | zero => simp [ExecSSE.orN]
  | succ n ih =>
    simp only [ExecSSE.orN, Nat.testBit_or, ih, List.range_succ, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false]

private theorem testBit_pick (l : Nat) (bit : Bool) (x i : Nat) (hi : i < l) :
    (if bit then x % 2 ^ l else x ^^^ (2 ^ l - 1)).testBit i = (x.testBit i == bit) := by
  cases bit
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi, Bool.bne_true, beq_false]
  · simp only [ite_true, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, beq_true]

/-- **VPTERNLOGQ**: Janus `ExecEVEX.ternlog 512 imm a b c` agrees bit-for-bit with `sail-x86`
`vpternlog` (`insn_evex_imm.sail:64-71, 763-790`) at every bit position `i < 512`. -/
theorem equiv_vpternlogq (imm a b c i : Nat) (hi : i < 512) :
    (ExecEVEX.ternlog 512 imm a b c).testBit i = sailVpternlogBit a b c imm i := by
  unfold ExecEVEX.ternlog sailVpternlogBit
  rw [testBit_orN]
  have htb : ∀ x j : Nat, ((x >>> j) &&& 1 = 1) ↔ x.testBit j = true := by
    intro x j
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, decide_eq_true_eq]
  have ha : (if (a >>> i) &&& 1 = 1 then 1 else 0) = if a.testBit i then 1 else 0 := by
    by_cases h : a.testBit i = true
    · rw [ite_eq_left ((htb a i).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((htb a i).1 h')), ite_eq_right h]
  have hb : (if (b >>> i) &&& 1 = 1 then 1 else 0) = if b.testBit i then 1 else 0 := by
    by_cases h : b.testBit i = true
    · rw [ite_eq_left ((htb b i).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((htb b i).1 h')), ite_eq_right h]
  have hc : (if (c >>> i) &&& 1 = 1 then 1 else 0) = if c.testBit i then 1 else 0 := by
    by_cases h : c.testBit i = true
    · rw [ite_eq_left ((htb c i).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((htb c i).1 h')), ite_eq_right h]
  rw [ha, hb, hc]
  have hpick : ∀ (bit : Bool) (x : Nat),
      (if bit = true then x % 2 ^ 512 else x ^^^ (2 ^ 512 - 1)).testBit i = (x.testBit i == bit) :=
    fun bit x => testBit_pick 512 bit x i hi
  have hterm : ∀ t : Nat,
      (if imm / 2 ^ t % 2 = 1 then
        (if decide (t / 4 % 2 = 1) = true then a % 2 ^ 512 else a ^^^ (2 ^ 512 - 1)) &&&
        (if decide (t / 2 % 2 = 1) = true then b % 2 ^ 512 else b ^^^ (2 ^ 512 - 1)) &&&
        (if decide (t % 2 = 1) = true then c % 2 ^ 512 else c ^^^ (2 ^ 512 - 1))
      else 0).testBit i =
      (imm.testBit t && (a.testBit i == decide (t / 4 % 2 = 1)) &&
       (b.testBit i == decide (t / 2 % 2 = 1)) && (c.testBit i == decide (t % 2 = 1))) := by
    intro t
    by_cases h : imm / 2 ^ t % 2 = 1
    · have ht : imm.testBit t = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; exact h
      rw [ite_eq_left h, ht, Nat.testBit_and, Nat.testBit_and, hpick, hpick, hpick, Bool.true_and]
    · have hf : imm.testBit t = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
      rw [ite_eq_right h, hf]; simp
  simp only [hterm]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.any_cons,
    List.any_nil, Bool.or_false]
  have hshift : ∀ t : Nat, decide (((imm >>> t) &&& 1) = 1) = imm.testBit t := by
    intro t; rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rw [hshift]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp

/-- **VPROLQ**: Janus `ExecEVEX.rotl 64 lane.toNat (imm % 64)` agrees with `sail-x86`
`packed_rotate(ROT_Left, 64, ..., imm)` (`insn_evex_int.sail:428-452`). -/
theorem equiv_vprolq (lane : W64) (imm : Nat) :
    BitVec.ofNat 64 (ExecEVEX.rotl 64 lane.toNat (imm % 64)) = sailVprolqLane lane imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold ExecEVEX.rotl sailVprolqLane
  have hlt := lane.isLt
  have hc : imm % 64 < 64 := Nat.mod_lt imm (by decide)
  have hpow : 2 ^ (imm % 64) * 2 ^ (64 - imm % 64) = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hc)]
  have hdiv : lane.toNat / 2 ^ (64 - imm % 64) < 2 ^ (imm % 64) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]; exact hlt
  have hdvd : 2 ^ (imm % 64) ∣ (lane.toNat * 2 ^ (imm % 64)) % 2 ^ 64 := by
    have h1 : 2 ^ (imm % 64) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (Nat.le_of_lt hc)
    exact (Nat.dvd_mod_iff h1).2 (Nat.dvd_mul_left _ _)
  have hmul : (lane.toNat * 2 ^ (imm % 64)) % 2 ^ 64 =
      2 ^ (imm % 64) * (((lane.toNat * 2 ^ (imm % 64)) % 2 ^ 64) / 2 ^ (imm % 64)) :=
    (Nat.mul_div_cancel' hdvd).symm
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_rotateLeft]
  simp only [hj, decide_true, Bool.true_and, Nat.mod_mod]
  rw [hmul, Nat.testBit_two_pow_mul_add _ hdiv]
  by_cases hjc : j < imm % 64
  · rw [ite_eq_left hjc, ite_eq_left hjc, Nat.testBit_div_two_pow]
    rw [show 64 - imm % 64 + j = j + (64 - imm % 64) by omega]
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
  · rw [ite_eq_right hjc, ite_eq_right hjc, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    rw [show j - imm % 64 + imm % 64 = j by omega]
    rw [decide_eq_true hj, Bool.true_and, Nat.mul_comm, Nat.testBit_two_pow_mul,
        decide_eq_true (Nat.le_of_not_lt hjc), Bool.true_and]
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]

/-- **VPXORQ**: Janus `ExecEVEX.evalOp (.logic .xor) 64 512 d a.toNat b.toNat` agrees with
`sail-x86` `VPXORQ` (`insn_evex_int.sail:207-210`, `insn_evex.sail:338-360`). -/
theorem equiv_vpxorq (d : Nat) (a b : W512) :
    BitVec.ofNat 512 (ExecEVEX.evalOp (.logic .xor) 64 512 d a.toNat b.toNat) = sailVpxorq a b := by
  apply BitVec.eq_of_toNat_eq
  simp [ExecEVEX.evalOp, sailVpxorq]

/-- **VMOVDQU64**: Janus `ExecEVEX.exec` on unmasked `EvexI.mov 64 512 false (.xmm d) (.xmm r) 0 false`
agrees with `sail-x86` `VMOVDQU64` (`insn_evex_int.sail:160-205`). -/
theorem equiv_vmovdqu64 (s : State) (next : W64) (pc d r : Nat) (ea : Addr → Nat) :
    ExecEVEX.exec s next pc ea (.mov 64 512 false (.xmm d) (.xmm r) 0 false) =
      .ok { ExecEVEX.setZ s 512 d (sailVmovdqu64 (BitVec.ofNat 512 (ExecEVEX.getZ s 512 r))).toNat with rip := next } := by
  simp only [ExecEVEX.exec, ExecEVEX.done, ExecEVEX.merge, ite_true, sailVmovdqu64, BitVec.toNat_ofNat]
  have hlt : ExecEVEX.getZ s 512 r < 2 ^ 512 := by
    simp only [ExecEVEX.getZ, State.zmm, State.ymm, ymmJoin, ite_true]
    have h1 := (s.xmm r).isLt
    have h2 := (s.ymmHi r).isLt
    have h3 := (s.zmmHi r).isLt
    have h128 : (2 ^ 128 : Nat) * 2 ^ 128 = 2 ^ 256 := by rw [← Nat.pow_add]
    have h256 : (2 ^ 256 : Nat) * 2 ^ 256 = 2 ^ 512 := by rw [← Nat.pow_add]
    omega
  rw [Nat.mod_eq_of_lt hlt]

end SailX86CrossCheck
