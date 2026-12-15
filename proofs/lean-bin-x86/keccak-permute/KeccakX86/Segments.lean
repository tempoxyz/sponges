/-
The three straight-line pieces of the function, run once through the abstract interpreter.
Each `*_ok` theorem is a closed Boolean check evaluated by the kernel (`decide +kernel`).
-/
import KeccakX86.Machine

namespace KeccakX86

/-- Where a lane lives during the round loop: a register or a frame slot. -/
inductive Wh where
  | r (n : Nat)
  | s (j : Nat)
deriving Repr, DecidableEq

/-- The location of lane `i` (row order `x + 5y`) at the top of the round loop. -/
def laneWh : List Wh := [.s 4, .s 13, .s 14, .s 5, .s 12, .s 6, .r 8, .s 7, .r 0, .s 16,
  .r 11, .r 9, .r 14, .r 13, .s 0, .r 10, .r 2, .s 8, .r 12, .r 15, .r 3, .s 11, .s 10, .s 1, .s 2]

def lw (i : Nat) : Wh := laneWh.getD i (.r 0)

/-- The environment variable that names the content of a location in `Agen`. -/
def Wh.var : Wh → Nat
  | .r n => n
  | .s j => 16 + j

def Wh.get (A : Abs) : Wh → E
  | .r n => A.R n
  | .s j => A.S j

def Wh.okB : Wh → Bool
  | .r n => n < 16 && n != 4
  | .s j => j < 32

/-- The 25 input lanes of a round, as expressions over `Agen`'s variables. -/
def L (i : Nat) : E := if i < 25 then .var (lw i).var else .lit 0

/-- The generic abstract state: every register, slot and buffer lane is its own variable. -/
def Agen : Abs := { R := fun n => .var n, S := fun j => .var (16 + j), B := fun i => .var (49 + i), sp := 16 }

/-- The state at entry (`rsp` at slot 31, the return address). -/
def Aentry : Abs := { Agen with sp := 31 }

/-- Prologue: the buffer pointer is `rdi` (variable 7). -/
def cfgP : Cfg := { pv := 7, rcOn := false, rcv := 0, rcDisp := 0, rcVar := 48 }
/-- Round body: `[rcx + 0x200218]` is the round constant (variable 48). -/
def cfgL : Cfg := { pv := 36, rcOn := true, rcv := 1, rcDisp := 0x200218, rcVar := 48 }
/-- Epilogue: the buffer pointer is reloaded from slot 20 (variable 36). -/
def cfgE : Cfg := { pv := 36, rcOn := false, rcv := 0, rcDisp := 0, rcVar := 48 }

def resP : Option Abs := runA cfgP 224 400 0 Aentry
def resL : Option Abs := runA cfgL 1171 400 224 Agen
def resE : Option Abs := runA cfgE 1395 400 1181 Agen

def checkP (A : Abs) : Bool :=
  A.sp == 16 && (List.range 25).all (fun i => (lw i).get A == .var (49 + i)) &&
  A.R 1 == .lit (2 ^ 64 - 192) && A.S 20 == .var 7 &&
  A.S 25 == .var 3 && A.S 26 == .var 12 && A.S 27 == .var 13 && A.S 28 == .var 14 &&
  A.S 29 == .var 15 && A.S 30 == .var 5 && A.S 31 == .var 47

def checkL (A : Abs) : Bool :=
  A.sp == 16 && A.R 1 == .var 1 && A.S 20 == .var 36 &&
  (List.range 7).all (fun t => A.S (25 + t) == .var (41 + t)) &&
  (List.range 25).all (fun i => E.norm ((lw i).get A) == E.norm (roundE L (.var 48) i))

def checkE (A : Abs) : Bool :=
  A.sp == 31 && (List.range 25).all (fun i => A.B i == .var (lw i).var) &&
  A.R 3 == .var 41 && A.R 12 == .var 42 && A.R 13 == .var 43 && A.R 14 == .var 44 &&
  A.R 15 == .var 45 && A.R 5 == .var 46 && A.S 31 == .var 47

def checkAll : Bool :=
  (List.range 25).all (fun i => (lw i).okB) &&
  (match resP with | some A => checkP A | none => false) &&
  (match resL with | some A => checkL A | none => false) &&
  (match resE with | some A => checkE A | none => false)

set_option maxRecDepth 100000 in
theorem checkAll_ok : checkAll = true := by decide +kernel

end KeccakX86
