/-
Binary-level constant-time architectural leakage trace proof for the compiled RustCrypto
`keccak::backends::soft::keccak_p::<u64, 24>` x86-64 ELF (`keccak_f1600_entry`).

We extend Janus's `Amd64` step semantics with an explicit architectural leakage event per
instruction — recording the instruction pointer (`rip`), all memory read addresses, all memory
write addresses, any shift/rotate amount, and any conditional branch outcome — and prove
`permute_ct_trace`: for ANY two secret 25-lane Keccak states at the same buffer address `P`
and stack frame `F`, executing the compiled ELF produces identical architectural leakage traces.
-/
import KeccakX86.Main

namespace KeccakX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Architectural leakage model over Janus Amd64 -/

/-- One instruction's architectural side-channel observation. -/
structure LeakEvent where
  rip : W64
  memReads : List Nat
  memWrites : List Nat
  shiftAmount : Option Nat
  branchTaken : Option Bool
deriving DecidableEq, Repr

/-- Extract the architectural leakage observation of a decoded Janus `Instr` at concrete state `s`. -/
def leakOfInstr (i : Instr) (len : Nat) (s : State) : LeakEvent :=
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  match i with
  | .push _ =>
      { rip := s.rip, memReads := [], memWrites := [(s.regs 4 - 8).toNat],
        shiftAmount := none, branchTaken := none }
  | .pop _ =>
      { rip := s.rip, memReads := [(s.regs 4).toNat], memWrites := [],
        shiftAmount := none, branchTaken := none }
  | .mov _ (.reg _) (.loc (.mem a)) =>
      { rip := s.rip, memReads := [(ea s next a).toNat], memWrites := [],
        shiftAmount := none, branchTaken := none }
  | .mov _ (.mem a) _ =>
      { rip := s.rip, memReads := [], memWrites := [(ea s next a).toNat],
        shiftAmount := none, branchTaken := none }
  | .alu _ _ (.reg _) (.loc (.mem a)) =>
      { rip := s.rip, memReads := [(ea s next a).toNat], memWrites := [],
        shiftAmount := none, branchTaken := none }
  | .alu _ _ (.mem a) _ =>
      let addr := (ea s next a).toNat
      { rip := s.rip, memReads := [addr], memWrites := [addr],
        shiftAmount := none, branchTaken := none }
  | .shift _ _ (.reg _) (.imm k) =>
      { rip := s.rip, memReads := [], memWrites := [],
        shiftAmount := some (k % 256 % 64), branchTaken := none }
  | .shift _ _ (.reg _) (.loc (.reg r)) =>
      { rip := s.rip, memReads := [], memWrites := [],
        shiftAmount := some ((s.regs r).toNat % 64), branchTaken := none }
  | .shift _ _ (.mem a) (.imm k) =>
      let addr := (ea s next a).toNat
      { rip := s.rip, memReads := [addr], memWrites := [addr],
        shiftAmount := some (k % 256 % 64), branchTaken := none }
  | .shift _ _ (.mem a) (.loc (.reg r)) =>
      let addr := (ea s next a).toNat
      { rip := s.rip, memReads := [addr], memWrites := [addr],
        shiftAmount := some ((s.regs r).toNat % 64), branchTaken := none }
  | .jcc cc _ =>
      { rip := s.rip, memReads := [], memWrites := [],
        shiftAmount := none, branchTaken := condition cc s.flags }
  | .ret _ =>
      { rip := s.rip, memReads := [(s.regs 4).toNat], memWrites := [],
        shiftAmount := none, branchTaken := none }
  | _ =>
      { rip := s.rip, memReads := [], memWrites := [],
        shiftAmount := none, branchTaken := none }

/-- Traced single-instruction execution over Janus `decode` + `exec`. -/
def stepTrace (bytes : List Nat) (s : State) : Except Unit (State × LeakEvent) :=
  match decode bytes with
  | none => .error ()
  | some (i, len) =>
    match exec i len s with
    | .ok s' => .ok (s', leakOfInstr i len s)
    | .error _ => .error ()

theorem stepTrace_of_decode {bytes : List Nat} {i : Instr} {len : Nat}
    (h : decode bytes = some (i, len)) (s : State) :
    stepTrace bytes s =
      match exec i len s with
      | .ok s' => .ok (s', leakOfInstr i len s)
      | .error _ => .error () := by
  simp [stepTrace, h]

theorem step_of_stepTrace {bytes : List Nat} {s s' : State} {ev : LeakEvent}
    (h : stepTrace bytes s = .ok (s', ev)) :
    Janus.Amd64.step bytes s = .ok s' := by
  unfold stepTrace at h
  cases hdec : decode bytes with
  | none => simp [hdec] at h
  | some p =>
    rcases p with ⟨i, len⟩
    simp only [hdec] at h
    rw [step_of_decode hdec]
    cases hex : exec i len s with
    | error e => simp [hex] at h
    | ok s1 => simp [hex] at h; rw [h.1]

/-- Multi-step traced execution of a Janus `Program`. -/
inductive StepsTrace (p : Program) : State → Nat → List LeakEvent → State → Prop where
  | refl (s : State) : StepsTrace p s 0 [] s
  | step {s s1 s2 : State} {n : Nat} {ev : LeakEvent} {tr : List LeakEvent} {bytes : List Nat}
      (hne : s.rip.toNat ≠ p.exitAddr)
      (hns : p.stubAt s.rip.toNat = none)
      (hf : p.fetch s.rip.toNat = some bytes)
      (hst : stepTrace bytes s = .ok (s1, ev))
      (hrest : StepsTrace p s1 n tr s2) :
      StepsTrace p s (n + 1) (ev :: tr) s2

theorem StepsTrace.single {p : Program} {s s' : State} {ev : LeakEvent} {bytes : List Nat}
    (hne : s.rip.toNat ≠ p.exitAddr) (hns : p.stubAt s.rip.toNat = none)
    (hf : p.fetch s.rip.toNat = some bytes) (hst : stepTrace bytes s = .ok (s', ev)) :
    StepsTrace p s 1 [ev] s' :=
  .step hne hns hf hst (.refl s')

theorem StepsTrace.trans {p : Program} {s0 s1 s2 : State} {n1 n2 : Nat} {tr1 tr2 : List LeakEvent}
    (h1 : StepsTrace p s0 n1 tr1 s1) (h2 : StepsTrace p s1 n2 tr2 s2) :
    StepsTrace p s0 (n1 + n2) (tr1 ++ tr2) s2 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hne hns hf hst _ ih =>
    simpa [Nat.succ_add, List.cons_append] using StepsTrace.step hne hns hf hst (ih h2)

theorem StepsTrace.toSteps {p : Program} {s s' : State} {n : Nat} {tr : List LeakEvent}
    (h : StepsTrace p s n tr s') : Program.Steps p s n s' := by
  induction h with
  | refl s => exact .refl s
  | step hne hns hf hst _ ih => exact .step hne hns hf (step_of_stepTrace hst) ih

/-! ## Secret-independent abstract leakage trace -/

/-- Public address of an abstract `Cell`, depending only on `F`, `P`, and public `ra`. -/
def Cell.pubAddr (F P ra : Nat) : Cell → Nat
  | .slot j => F + 8 * j
  | .buf i => P + 8 * i
  | .rc => ra

theorem Cell.pubAddr_eq (c : Ctx) (cl : Cell) : cl.pubAddr c.F c.P c.ra = cl.addr c := by
  cases cl <;> rfl

/-- Secret-independent leakage event predicted for one abstract `Op` at code offset `pc`. -/
def opLeak (cfg : Cfg) (A : Abs) (F P ra pc : Nat) : Op → LeakEvent
  | .push _ =>
      { rip := BitVec.ofNat 64 (base + pc), memReads := [],
        memWrites := [F + 8 * (A.sp - 1)], shiftAmount := none, branchTaken := none }
  | .pop _ =>
      { rip := BitVec.ofNat 64 (base + pc), memReads := [F + 8 * A.sp],
        memWrites := [], shiftAmount := none, branchTaken := none }
  | .movRM _ a =>
      let rd := match cellOf cfg A a with | some cl => [cl.pubAddr F P ra] | none => []
      { rip := BitVec.ofNat 64 (base + pc), memReads := rd,
        memWrites := [], shiftAmount := none, branchTaken := none }
  | .movMR a _ =>
      let wr := match cellOf cfg A a with | some cl => [cl.pubAddr F P ra] | none => []
      { rip := BitVec.ofNat 64 (base + pc), memReads := [],
        memWrites := wr, shiftAmount := none, branchTaken := none }
  | .xorRM _ a | .andRM _ a =>
      let rd := match cellOf cfg A a with | some cl => [cl.pubAddr F P ra] | none => []
      { rip := BitVec.ofNat 64 (base + pc), memReads := rd,
        memWrites := [], shiftAmount := none, branchTaken := none }
  | .xorMR a _ =>
      let rw := match cellOf cfg A a with | some cl => [cl.pubAddr F P ra] | none => []
      { rip := BitVec.ofNat 64 (base + pc), memReads := rw,
        memWrites := rw, shiftAmount := none, branchTaken := none }
  | .rolRI _ k =>
      { rip := BitVec.ofNat 64 (base + pc), memReads := [],
        memWrites := [], shiftAmount := some (k % 256 % 64), branchTaken := none }
  | .rolMI a k =>
      let rw := match cellOf cfg A a with | some cl => [cl.pubAddr F P ra] | none => []
      { rip := BitVec.ofNat 64 (base + pc), memReads := rw,
        memWrites := rw, shiftAmount := some (k % 256 % 64), branchTaken := none }
  | .movRR _ _ | .movRI _ _ | .xorRR _ _ | .andRR _ _ | .subSP _ | .addSP _ | .notR _ | .nop =>
      { rip := BitVec.ofNat 64 (base + pc), memReads := [],
        memWrites := [], shiftAmount := none, branchTaken := none }

/-- Purely public trace and step count of a straight-line segment executed by `runA`. -/
def runALeak (cfg : Cfg) (stop F P ra : Nat) : Nat → Nat → Abs → Nat × List LeakEvent
  | 0, _, _ => (0, [])
  | fuel + 1, pc, A =>
    if pc = stop then (0, []) else
    if pc < codeLen then
      match decode (window pc) with
      | some (i, len) =>
        match Op.ofInstr i with
        | some op =>
          if op.toInstr = i then
            match aexec cfg A op with
            | some A' =>
              let (n, tr) := runALeak cfg stop F P ra fuel (pc + len) A'
              (n + 1, opLeak cfg A F P ra pc op :: tr)
            | none => (0, [])
          else (0, [])
        | none => (0, [])
      | none => (0, [])
    else (0, [])

theorem aexec_leak_eq {cfg : Cfg} {c : Ctx} {A A' : Abs} {s : State} {op : Op} {pc len : Nat}
    (hw : WF cfg c) (hr : Rep c A s) (h : aexec cfg A op = some A')
    (hrip : s.rip = BitVec.ofNat 64 (base + pc)) :
    leakOfInstr op.toInstr len s = opLeak cfg A c.F c.P c.ra pc op := by
  have hb := hw.bound.1
  cases op with
  | push r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      have ha : (s.regs 4 - 8).toNat = c.F + 8 * (A.sp - 1) := by
        have := rsp_sub hb hr (k := 1) hc.2
        simp only [Nat.mul_one] at this
        rw [show (8 : W64) = BitVec.ofNat 64 8 from rfl, this]
        have := hr.sp
        simp only [BitVec.toNat_ofNat]; omega
      simp only [Op.toInstr, leakOfInstr, opLeak, hrip, ha]
    · cases h
  | pop r =>
    simp only [aexec] at h
    split at h
    · have ha : (s.regs 4).toNat = c.F + 8 * A.sp := rsp_toNat hb hr
      simp only [Op.toInstr, leakOfInstr, opLeak, hrip, ha]
    · cases h
  | movRR d r => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | movRI d k => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | xorRR d r => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | andRR d r => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | subSP k => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | addSP k => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | notR d => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | rolRI d k => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | nop => simp [Op.toInstr, leakOfInstr, opLeak, hrip]
  | movRM d a =>
    simp only [aexec] at h
    split at h
    · cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        have hea : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        simp only [Op.toInstr, leakOfInstr, opLeak, hrip, hcl, hea, Cell.pubAddr_eq]
    · cases h
  | movMR a r =>
    simp only [aexec] at h
    split at h
    · cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        have hea : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        simp only [Op.toInstr, leakOfInstr, opLeak, hrip, hcl, hea, Cell.pubAddr_eq]
    · cases h
  | xorRM d a =>
    simp only [aexec] at h
    split at h
    · cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        have hea : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        simp only [Op.toInstr, leakOfInstr, opLeak, hrip, hcl, hea, Cell.pubAddr_eq]
    · cases h
  | andRM d a =>
    simp only [aexec] at h
    split at h
    · cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        have hea : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        simp only [Op.toInstr, leakOfInstr, opLeak, hrip, hcl, hea, Cell.pubAddr_eq]
    · cases h
  | xorMR a r =>
    simp only [aexec] at h
    split at h
    · cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        have hea : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        simp only [Op.toInstr, leakOfInstr, opLeak, hrip, hcl, hea, Cell.pubAddr_eq]
    · cases h
  | rolMI a k =>
    simp only [aexec] at h
    split at h
    · cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        have hea : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        simp only [Op.toInstr, leakOfInstr, opLeak, hrip, hcl, hea, Cell.pubAddr_eq]
    · cases h

theorem runA_trace_sound {cfg : Cfg} {c : Ctx} {stop ret : Nat} (hw : WF cfg c) (hret : OutCode ret) :
    ∀ fuel pc A A' s, runA cfg stop fuel pc A = some A' → Rep c A s →
      s.rip = BitVec.ofNat 64 (base + pc) →
      ∃ s', StepsTrace (program.withExit ret) s
          (runALeak cfg stop c.F c.P c.ra fuel pc A).1
          (runALeak cfg stop c.F c.P c.ra fuel pc A).2 s' ∧
        Rep c A' s' ∧ s'.rip = BitVec.ofNat 64 (base + stop) := by
  intro fuel
  induction fuel with
  | zero => intro pc A A' s h; simp [runA] at h
  | succ fuel ih =>
    intro pc A A' s h hr hrip
    unfold runA at h
    unfold runALeak
    split at h
    · rename_i hpc
      cases h; subst hpc
      simp only [ite_true]
      exact ⟨s, .refl s, hr, hrip⟩
    · rename_i hne
      simp only [hne, ite_false]
      split at h
      · rename_i hlt
        simp only [hlt, ite_true]
        split at h
        · rename_i i len hdec
          simp only [hdec]
          split at h
          · rename_i op hop
            simp only [hop]
            split at h
            · rename_i heq
              simp only [heq, ite_true]
              split at h
              · rename_i A1 hA1
                simp only [hA1]
                subst heq
                obtain ⟨s1, hex, hr1, hrip1⟩ := aexec_sound hw hr hA1 len
                have hlk := aexec_leak_eq hw hr hA1 (len := len) hrip
                have hst : stepTrace (window pc) s = .ok (s1, opLeak cfg A c.F c.P c.ra pc op) := by
                  rw [stepTrace_of_decode hdec, hex, hlk]
                have hrip1' : s1.rip = BitVec.ofNat 64 (base + (pc + len)) := by
                  rw [hrip1, hrip, rip_toNat hlt]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ofNat, Nat.mod_mod, Nat.add_assoc]
                obtain ⟨s', hs, hr', hrip'⟩ := ih (pc + len) A1 A' s1 h hr1 hrip1'
                refine ⟨s', .step ?_ (stubAt_none ret _) ?_ hst hs, hr', hrip'⟩
                · rw [hrip, rip_toNat hlt, Program.exitAddr_withExit]; unfold OutCode at hret; omega
                · rw [hrip, rip_toNat hlt]; exact fetch_at ret pc hlt
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

/-! ## Public traces for the three control instructions and full permutation -/

def evAdd : LeakEvent :=
  { rip := BitVec.ofNat 64 (base + 1171), memReads := [], memWrites := [],
    shiftAmount := none, branchTaken := none }

def evJne (k : Nat) : LeakEvent :=
  { rip := BitVec.ofNat 64 (base + 1175), memReads := [], memWrites := [],
    shiftAmount := none, branchTaken := some (!decide (k + 1 = 24)) }

def evRet (F : Nat) : LeakEvent :=
  { rip := BitVec.ofNat 64 (base + 1395), memReads := [F + 248], memWrites := [],
    shiftAmount := none, branchTaken := none }

theorem stepTrace_of_step {bytes : List Nat} {i : Instr} {len : Nat} {s s' : State}
    (hdec : decode bytes = some (i, len)) (hst : Janus.Amd64.step bytes s = .ok s') :
    stepTrace bytes s = .ok (s', leakOfInstr i len s) := by
  rw [step_of_decode hdec] at hst
  rw [stepTrace_of_decode hdec, hst]

theorem stepTrace_add (s : State) (hrip : s.rip = BitVec.ofNat 64 (base + 1171)) :
    stepTrace (window 1171) s =
      .ok (((s.setReg 1 (s.regs 1 + 8)).setFlags (addFlags (s.regs 1) (8 : W) false).2).setRip
        (BitVec.ofNat 64 (base + 1175)), evAdd) := by
  rw [stepTrace_of_step decode_add (step_add s hrip)]
  show Except.ok (_, ({ rip := s.rip, memReads := [], memWrites := [], shiftAmount := none, branchTaken := none } : LeakEvent)) = _
  rw [hrip]; rfl

theorem stepTrace_jne (s : State) (z : Bool) (hrip : s.rip = BitVec.ofNat 64 (base + 1175))
    (hz : s.flags.zf = some z) :
    stepTrace (window 1175) s =
      .ok (s.setRip (BitVec.ofNat 64 (base + if z then 1181 else 224)),
        { rip := BitVec.ofNat 64 (base + 1175), memReads := [], memWrites := [],
          shiftAmount := none, branchTaken := some (!z) }) := by
  rw [stepTrace_of_step decode_jne (step_jne s z hrip hz)]
  simp only [leakOfInstr, condition, hz, hrip, Option.map_some, ite_true]

theorem stepTrace_ret (s : State) (a v : Nat) (hrsp : s.regs 4 = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hacc : s.mem.accessible a 8 false = true) (hv : s.mem.readLE a 8 = v)
    (hv47 : v < 2 ^ 47) (hrip : s.rip = BitVec.ofNat 64 (base + 1395)) :
    stepTrace (window 1395) s =
      .ok ((s.setReg 4 (s.regs 4 + 8)).setRip (BitVec.ofNat 64 v),
        { rip := BitVec.ofNat 64 (base + 1395), memReads := [a], memWrites := [],
          shiftAmount := none, branchTaken := none }) := by
  rw [stepTrace_of_step decode_ret (step_ret s a v hrsp ha hacc hv hv47)]
  simp only [leakOfInstr, hrip, hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem singleTrace_at {ret pc : Nat} (hret : OutCode ret) (hpc : pc < codeLen)
    {s s' : State} {ev : LeakEvent}
    (hrip : s.rip = BitVec.ofNat 64 (base + pc)) (hst : stepTrace (window pc) s = .ok (s', ev)) :
    StepsTrace (program.withExit ret) s 1 [ev] s' :=
  StepsTrace.single (by rw [hrip]; exact notExit hret hpc) (stubAt_none ret _)
    (by rw [hrip, rip_toNat hpc]; exact fetch_at ret pc hpc) hst

/-- Public trace and step count of round `k`. -/
def roundLeak (F P k : Nat) : Nat × List LeakEvent :=
  let r := runALeak cfgL 1171 F P (rodataBase + 8 * k) 400 224 Agen
  (r.1 + 1 + 1, r.2 ++ [evAdd] ++ [evJne k])

/-- Public trace and step count of the remaining `n + 1` rounds starting from `k`. -/
def loopLeak (F P : Nat) : Nat → Nat → Nat × List LeakEvent
  | 0, k => roundLeak F P k
  | n + 1, k =>
    let r1 := roundLeak F P k
    let r2 := loopLeak F P n (k + 1)
    (r1.1 + r2.1, r1.2 ++ r2.2)

/-- Complete public architectural leakage trace (and step count) of `keccak_f1600_entry`,
depending ONLY on stack frame address `F` and buffer address `P`. -/
def expectedTrace (F P : Nat) : Nat × List LeakEvent :=
  let r1 := runALeak cfgP 224 F P 0 400 0 Aentry
  let r2 := loopLeak F P 23 0
  let r3 := runALeak cfgE 1395 F P 0 400 1181 Agen
  (r1.1 + (r2.1 + (r3.1 + 1)), r1.2 ++ (r2.2 ++ (r3.2 ++ [evRet F])))

theorem body_trace {F P : Nat} {m0 : Memory} {sav : Nat → W} {a0 : Spec.Keccak.State} {ret : Nat}
    (hS : Setup F P m0) (ha0 : a0.size = 25) (hret : OutCode ret) {k : Nat} (hk : k < 24)
    {s : State} (hI : Inv F P m0 sav a0 k s) (hrip : s.rip = BitVec.ofNat 64 (base + 224)) :
    ∃ s', StepsTrace (program.withExit ret) s (roundLeak F P k).1 (roundLeak F P k).2 s' ∧
      Inv F P m0 sav a0 (k + 1) s' ∧
      s'.rip = BitVec.ofNat 64 (base + if k + 1 = 24 then 1181 else 224) := by
  obtain ⟨AL, hres, hchk⟩ := resL_spec
  obtain ⟨hsp, hr1, hs20, hsv, hln⟩ := checkL_spec hchk
  have hrep : Rep (ctxOf F P m0 s (BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8))
      (rodataBase + 8 * k)) Agen s :=
    rep_gen (sp := 16) _ (by decide) hI.rsp hI.out hI.regions
  have e36 : envOf F P s (BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8)) 36 = BitVec.ofNat 64 P :=
    (envOf_var (w := .s 20) rfl).trans hI.p20
  have e1 : envOf F P s (BitVec.ofNat 64 (m0.readLE (rodataBase + 8 * k) 8)) 1 = s.regs 1 :=
    envOf_var (w := .r 1) rfl
  have hwf := hS.wfL hk e36 (e1.trans hI.rcx) rfl
  obtain ⟨s1, hst1, hrep1, hrip1⟩ :=
    runA_trace_sound hwf hret 400 224 Agen AL s (by unfold resL at hres; exact hres) hrep hrip
  have hr1v : s1.regs 1 = s.regs 1 := by
    rw [hrep1.reg 1 (by decide), hr1]; exact e1
  have hst2 := stepTrace_add s1 hrip1
  have hz : (((s1.setReg 1 (s1.regs 1 + 8)).setFlags (addFlags (s1.regs 1) (8 : W) false).2).setRip
      (BitVec.ofNat 64 (base + 1175))).flags.zf = some (decide (k + 1 = 24)) := by
    show (addFlags (s1.regs 1) (8 : W) false).2.zf = _
    rw [addFlags_zf, addFlags_false_fst, hr1v, hI.rcx, rcx_next hk]
    simp only [rcx_zero hk]
  have hst3 := stepTrace_jne _ _ rfl hz
  refine ⟨_, (hst1.trans (singleTrace_at hret (by decide) hrip1 hst2)).trans
    (singleTrace_at hret (by decide) rfl hst3), ?_, ?_⟩
  · have hreg : ∀ n, n ≠ 1 → ((((s1.setReg 1 (s1.regs 1 + 8)).setFlags
        (addFlags (s1.regs 1) (8 : W) false).2).setRip (BitVec.ofNat 64 (base + 1175))).setRip
        (BitVec.ofNat 64 (base + if decide (k + 1 = 24) = true then 1181 else 224))).regs n =
        s1.regs n := by
      intro n hn; simp only [State.setRip, State.setFlags, State.setReg, ite_eq_right hn]
    have hloc : ∀ w, w ≠ .r 1 → locVal F ((((s1.setReg 1 (s1.regs 1 + 8)).setFlags
        (addFlags (s1.regs 1) (8 : W) false).2).setRip (BitVec.ofNat 64 (base + 1175))).setRip
        (BitVec.ofNat 64 (base + if decide (k + 1 = 24) = true then 1181 else 224))) w =
        locVal F s1 w := by
      intro w hw
      cases w with
      | r n => exact hreg n (fun h => hw (by rw [h]))
      | s j => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, hrep1.out, hrep1.regions⟩
    · rw [hreg 4 (by decide), hrep1.rsp, hsp]
    · simp only [State.setRip, State.setFlags, State.setReg, ↓reduceIte]
      rw [hr1v, hI.rcx, rcx_next hk]
    · show slotV F s1 20 = _
      have := hrep1.slot 20 (by decide)
      simp only at this
      rw [slotV, this, hs20]; exact e36
    · intro t ht
      show slotV F s1 (25 + t) = _
      have := hrep1.slot (25 + t) (by omega)
      simp only at this
      rw [slotV, this, hsv t ht, ← hI.sav t ht]
      have hv : 41 + t = (Wh.s (25 + t)).var := by simp only [Wh.var]; omega
      show envOf F P s _ (41 + t) = _
      rw [hv, envOf_var (by simp only [Wh.okB, decide_eq_true_eq]; omega)]
      rfl
    · intro i hi
      rw [hloc _ (lanes_ne_r1 i hi), iter_succ a0 hk]
      exact lane_step (iter_size ha0 k) hrep1 hln
        (fun j hj => (envOf_var (lanes_ok j hj)).trans (hI.lanes j hj))
        (envOf_48.trans (rc_word hS.data hk)) i hi
  · simp only [decide_eq_true_eq]; rfl

theorem loop_trace {F P : Nat} {m0 : Memory} {sav : Nat → W} {a0 : Spec.Keccak.State} {ret : Nat}
    (hS : Setup F P m0) (ha0 : a0.size = 25) (hret : OutCode ret) :
    ∀ n k s, k + n = 23 → Inv F P m0 sav a0 k s → s.rip = BitVec.ofNat 64 (base + 224) →
      ∃ s', StepsTrace (program.withExit ret) s (loopLeak F P n k).1 (loopLeak F P n k).2 s' ∧
        Inv F P m0 sav a0 24 s' ∧ s'.rip = BitVec.ofNat 64 (base + 1181) := by
  intro n
  induction n with
  | zero =>
    intro k s hk hI hrip
    obtain ⟨s', h1, h2, h3⟩ := body_trace hS ha0 hret (by omega) hI hrip
    have hk' : k + 1 = 24 := by omega
    rw [hk'] at h2
    rw [ite_eq_left hk'] at h3
    exact ⟨s', h1, h2, h3⟩
  | succ n ih =>
    intro k s hk hI hrip
    obtain ⟨s', h1, h2, h3⟩ := body_trace hS ha0 hret (by omega) hI hrip
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s2, g1, g2, g3⟩ := ih (k + 1) s' (by omega) h2 h3
    exact ⟨s2, h1.trans g1, g2, g3⟩

theorem prologue_trace {F P : Nat} {ret : Nat} {s0 : State} (hS : Setup F P s0.mem) (hret : OutCode ret)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrsp : s0.regs 4 = BitVec.ofNat 64 (F + 248))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 P) :
    ∃ s', StepsTrace (program.withExit ret) s0
        (runALeak cfgP 224 F P 0 400 0 Aentry).1 (runALeak cfgP 224 F P 0 400 0 Aentry).2 s' ∧
      Inv F P s0.mem (fun t => envOf F P s0 0 (savVar t)) (lanesAt s0.mem P) 0 s' ∧
      s'.rip = BitVec.ofNat 64 (base + 224) := by
  obtain ⟨AP, hres, hchk⟩ := resP_spec
  obtain ⟨hsp, hln, hr1, hs20, hsv⟩ := checkP_spec hchk
  have hrep : Rep (ctxOf F P s0.mem s0 0 0) Aentry s0 :=
    rep_gen (sp := 31) _ (by decide) hrsp (fun _ _ => rfl) rfl
  have e7 : envOf F P s0 0 7 = BitVec.ofNat 64 P := (envOf_var (w := .r 7) rfl).trans hrdi
  have hwf : WF cfgP { F := F, P := P, m0 := s0.mem, env := envOf F P s0 0, ra := 0 } :=
    hS.wf e7 rfl
  obtain ⟨s1, hst1, hrep1, hrip1⟩ :=
    runA_trace_sound hwf hret 400 0 Aentry AP s0 (by unfold resP at hres; exact hres) hrep
      (by rw [hrip]; rfl)
  refine ⟨s1, hst1, ⟨?_, ?_, ?_, ?_, ?_, hrep1.out, hrep1.regions⟩, hrip1⟩
  · rw [hrep1.rsp, hsp]
  · rw [hrep1.reg 1 (by decide), hr1]; rfl
  · have := hrep1.slot 20 (by decide)
    simp only at this
    rw [slotV, this, hs20]; exact e7
  · intro t ht
    have := hrep1.slot (25 + t) (by omega)
    simp only at this
    rw [slotV, this, hsv t ht]; rfl
  · intro i hi
    rw [locVal_of_rep' hrep1 (lanes_ok i hi), hln i hi]
    show envOf F P s0 0 (49 + i) = (lanesAt s0.mem P)[i]!
    rw [envOf_buf, lanesAt_get _ _ hi]

theorem epilogue_trace {F P : Nat} {m0 : Memory} {sav : Nat → W} {a0 : Spec.Keccak.State} {ret : Nat}
    (hS : Setup F P m0) (hret : OutCode ret) {s : State} (hI : Inv F P m0 sav a0 24 s)
    (hrip : s.rip = BitVec.ofNat 64 (base + 1181)) :
    ∃ s', StepsTrace (program.withExit ret) s
        (runALeak cfgE 1395 F P 0 400 1181 Agen).1 (runALeak cfgE 1395 F P 0 400 1181 Agen).2 s' ∧
      s'.rip = BitVec.ofNat 64 (base + 1395) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 8 * 31) ∧
      (∀ i, i < 25 → BitVec.ofNat 64 (s'.mem.readLE (P + 8 * i) 8) = (iter 24 a0)[i]!) ∧
      slotV F s' 31 = sav 6 ∧
      s'.mem.regions = m0.regions := by
  obtain ⟨AE, hres, hchk⟩ := resE_spec
  obtain ⟨hsp, hB, -, -, -, -, -, -, h31⟩ := checkE_spec hchk
  have hrep : Rep (ctxOf F P m0 s 0 0) Agen s :=
    rep_gen (sp := 16) _ (by decide) hI.rsp hI.out hI.regions
  have e36 : envOf F P s 0 36 = BitVec.ofNat 64 P := (envOf_var (w := .s 20) rfl).trans hI.p20
  have hwf : WF cfgE { F := F, P := P, m0 := m0, env := envOf F P s 0, ra := 0 } := hS.wf e36 rfl
  obtain ⟨s1, hst1, hrep1, hrip1⟩ :=
    runA_trace_sound hwf hret 400 1181 Agen AE s (by unfold resE at hres; exact hres) hrep hrip
  refine ⟨s1, hst1, hrip1, ?_, ?_, ?_, hrep1.regions⟩
  · rw [hrep1.rsp, hsp]
  · intro i hi
    have := hrep1.buf i hi
    simp only at this
    rw [this, hB i hi]
    show envOf F P s 0 (lw i).var = _
    rw [envOf_var (lanes_ok i hi)]; exact hI.lanes i hi
  · have := hrep1.slot 31 (by decide)
    simp only at this
    rw [slotV, this, h31]
    have hv : (47 : Nat) = (Wh.s (25 + 6)).var := by decide
    show envOf F P s 0 47 = _
    rw [hv, envOf_var (by decide)]
    exact hI.sav 6 (by decide)

/-- Executing `keccak_f1600_entry` produces the fixed public trace `expectedTrace F P`,
independent of the secret 25-lane Keccak state and register contents. -/
theorem permute_trace_det (s0 : State) (F P : Nat) (hS : Setup F P s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrsp : s0.regs 4 = BitVec.ofNat 64 (F + 248))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 P)
    (hret : OutCode (s0.mem.readLE (F + 248) 8)) (hret47 : s0.mem.readLE (F + 248) 8 < 2 ^ 47) :
    ∃ s', StepsTrace (program.withExit (s0.mem.readLE (F + 248) 8)) s0
        (expectedTrace F P).1 (expectedTrace F P).2 s' ∧
      lanesAt s'.mem P = Spec.Keccak.permute (lanesAt s0.mem P) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE (F + 248) 8) := by
  have hFb := accessible_bound s0.mem hS.fr
  obtain ⟨s1, p1, I1, r1⟩ := prologue_trace hS hret hrip hrsp hrdi
  obtain ⟨s2, p2, I2, r2⟩ := loop_trace hS (lanesAt_size _ _) hret 23 0 s1 rfl I1 r1
  obtain ⟨s3, p3, r3, sp3, buf3, g31, reg3⟩ := epilogue_trace hS hret I2 r2
  have hsp3 : s3.regs 4 = BitVec.ofNat 64 (F + 248) := by rw [sp3]
  have hacc : s3.mem.accessible (F + 248) 8 false = true := by
    rw [accessible_congr reg3]
    exact accessible_mono _ (accessible_read_of_write _ hS.fr) (by omega) (by omega)
  have hv : s3.mem.readLE (F + 248) 8 = s0.mem.readLE (F + 248) 8 := by
    have h1 : slotV F s3 31 = BitVec.ofNat 64 (s0.mem.readLE (F + 248) 8) := by
      rw [g31]; simp only [envOf, savVar]; rfl
    have h2 := congrArg BitVec.toNat h1
    have l1 := readLE_lt s3.mem (F + 248) 8
    have l2 := readLE_lt s0.mem (F + 248) 8
    simp only [slotV, BitVec.toNat_ofNat, show F + 8 * 31 = F + 248 by omega] at h2
    rw [Nat.mod_eq_of_lt (by simpa using l1), Nat.mod_eq_of_lt (by simpa using l2)] at h2
    exact h2
  have hst4 := stepTrace_ret s3 (F + 248) _ hsp3 (by omega) hacc hv hret47 r3
  refine ⟨_, p1.trans (p2.trans (p3.trans (singleTrace_at hret (by decide) r3 hst4))), ?_, rfl⟩
  rw [← iter_24]
  refine arr_eq (lanesAt_size _ _) (iter_size (lanesAt_size _ _) 24) (fun i hi => ?_)
  rw [lanesAt_get _ _ hi]
  exact buf3 i hi

/-- **Binary-level constant-time trace theorem (`permute_ct_trace`)**:
For ANY two initial machine states `s1, s2` holding arbitrary secret 25-lane Keccak states at
the same buffer address `P` and stack frame `F`, executing the compiled RustCrypto
`keccak::f1600` x86-64 ELF (`keccak_f1600_entry`) produces **identical architectural leakage
traces** (`tr1 = tr2`): identical `rip` sequence, identical memory read/write addresses,
identical shift/rotate amounts, and identical conditional branch outcomes. -/
theorem permute_ct_trace (s1 s2 : State) (F P : Nat)
    (hS1 : Setup F P s1.mem) (hS2 : Setup F P s2.mem)
    (hrip1 : s1.rip = BitVec.ofNat 64 base) (hrip2 : s2.rip = BitVec.ofNat 64 base)
    (hrsp1 : s1.regs 4 = BitVec.ofNat 64 (F + 248)) (hrsp2 : s2.regs 4 = BitVec.ofNat 64 (F + 248))
    (hrdi1 : s1.regs 7 = BitVec.ofNat 64 P) (hrdi2 : s2.regs 7 = BitVec.ofNat 64 P)
    (hret1 : OutCode (s1.mem.readLE (F + 248) 8)) (hret1_47 : s1.mem.readLE (F + 248) 8 < 2 ^ 47)
    (hret2 : OutCode (s2.mem.readLE (F + 248) 8)) (hret2_47 : s2.mem.readLE (F + 248) 8 < 2 ^ 47) :
    ∃ n s1' s2' tr1 tr2,
      StepsTrace (program.withExit (s1.mem.readLE (F + 248) 8)) s1 n tr1 s1' ∧
      StepsTrace (program.withExit (s2.mem.readLE (F + 248) 8)) s2 n tr2 s2' ∧
      lanesAt s1'.mem P = Spec.Keccak.permute (lanesAt s1.mem P) ∧
      lanesAt s2'.mem P = Spec.Keccak.permute (lanesAt s2.mem P) ∧
      tr1 = tr2 := by
  obtain ⟨s1', htr1, hbuf1, _⟩ := permute_trace_det s1 F P hS1 hrip1 hrsp1 hrdi1 hret1 hret1_47
  obtain ⟨s2', htr2, hbuf2, _⟩ := permute_trace_det s2 F P hS2 hrip2 hrsp2 hrdi2 hret2 hret2_47
  exact ⟨(expectedTrace F P).1, s1', s2', (expectedTrace F P).2, (expectedTrace F P).2,
    htr1, htr2, hbuf1, hbuf2, rfl⟩

end KeccakX86
