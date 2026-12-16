/-
Exact Lean 4 transcription of the `shina-lab/sail-x86` operational semantics
(pinned at commit `518a8d48c2e6b5d776c0c260022957a08e38ae05`)
covering 100% of decoded operand forms in the verified scalar Keccak x86-64 ELF
(keccak-permute / keccak_f1600_entry, 19/19 operand forms, 349/349 instructions)
plus 4 core AVX-512 EVEX kernels (VPTERNLOGQ, VPROLQ, VPXORQ, unmasked reg-reg VMOVDQU64).
Exact operand-form coverage for both keccak-permute and keccak-avx512 is audited by check_coverage.py.

Every definition cites the exact file and line range in `sail-x86/model/`.
-/
import Janus.Amd64.Run

namespace SailX86CrossCheck

abbrev W64 := BitVec 64
abbrev W512 := BitVec 512

/-- Status flags modeled in `sail-x86/model/rflags.sail:6-11`.
`none` models `undefined` in Sail (e.g. AF after logical ops, OF after rotate by count ≠ 1). -/
structure SailFlags where
  cf : Option Bool
  pf : Option Bool
  af : Option Bool
  zf : Option Bool
  sf : Option Bool
  of : Option Bool
deriving DecidableEq, Repr

/-! ## Flags and condition codes (`sail-x86/model/rflags.sail:88-222`) -/

/-- `compute_PF` (`sail-x86/model/rflags.sail:88-95`):
```sail
let r4 : bits(4) = val8[7..4] ^ val8[3..0];
let r2 : bits(2) = r4[3..2] ^ r4[1..0];
let r1 : bits(1) = r2[1] ^ r2[0];
(~(r1))[0]
``` -/
def sailComputePF (val8 : BitVec 8) : Bool :=
  let r4 : BitVec 4 := val8.extractLsb' 4 4 ^^^ val8.extractLsb' 0 4
  let r2 : BitVec 2 := r4.extractLsb' 2 2 ^^^ r4.extractLsb' 0 2
  let r1 : BitVec 1 := r2.extractLsb' 1 1 ^^^ r2.extractLsb' 0 1
  (~~~r1).getLsbD 0

/-- `update_SF_ZF_PF` (`sail-x86/model/rflags.sail:99-105`):
`SF = result[63]`, `ZF = ((0b0 @ result) - 1)[64]`, `PF = compute_PF(result[7..0])`. -/
def sailSF (result : W64) : Bool := result.getLsbD 63

def sailZF (result : W64) : Bool :=
  let wide : BitVec 65 := BitVec.zeroExtend 65 result - 1
  wide.getLsbD 64

def sailPF (result : W64) : Bool :=
  sailComputePF (result.extractLsb' 0 8)

/-- `update_flags_add` (`sail-x86/model/rflags.sail:128-139`). -/
def sailFlagsAdd (result a b : W64) : SailFlags :=
  let cfWide : BitVec 65 := BitVec.zeroExtend 65 a + BitVec.zeroExtend 65 b
  let ofBit : Bool := (!(a.getLsbD 63 != b.getLsbD 63)) && (result.getLsbD 63 != a.getLsbD 63)
  let afWide : BitVec 5 := BitVec.zeroExtend 5 (a.extractLsb' 0 4) + BitVec.zeroExtend 5 (b.extractLsb' 0 4)
  { cf := some (cfWide.getLsbD 64), pf := some (sailPF result), af := some (afWide.getLsbD 4),
    zf := some (sailZF result), sf := some (sailSF result), of := some ofBit }

/-- `update_flags_sub` (`sail-x86/model/rflags.sail:142-153`). -/
def sailFlagsSub (result a b : W64) : SailFlags :=
  let cfWide : BitVec 65 := BitVec.zeroExtend 65 a - BitVec.zeroExtend 65 b
  let ofBit : Bool := (a.getLsbD 63 != b.getLsbD 63) && (result.getLsbD 63 != a.getLsbD 63)
  let afWide : BitVec 5 := BitVec.zeroExtend 5 (a.extractLsb' 0 4) - BitVec.zeroExtend 5 (b.extractLsb' 0 4)
  { cf := some (cfWide.getLsbD 64), pf := some (sailPF result), af := some (afWide.getLsbD 4),
    zf := some (sailZF result), sf := some (sailSF result), of := some ofBit }

/-- `update_flags_logic` (`sail-x86/model/rflags.sail:216-222`). -/
def sailFlagsLogic (result : W64) : SailFlags :=
  { cf := some false, pf := some (sailPF result), af := none,
    zf := some (sailZF result), sf := some (sailSF result), of := some false }

/-- `eval_cc` (`sail-x86/model/rflags.sail:191-212`) for all 16 x86 condition codes `0..15`. -/
def sailEvalCC (cc : Nat) (cf pf zf sf of_ : Bool) : Bool :=
  let sf_ne_of := sf != of_
  match cc with
  | 0  => of_
  | 1  => !of_
  | 2  => cf
  | 3  => !cf
  | 4  => zf
  | 5  => !zf
  | 6  => cf || zf
  | 7  => !cf && !zf
  | 8  => sf
  | 9  => !sf
  | 10 => pf
  | 11 => !pf
  | 12 => sf_ne_of
  | 13 => !sf_ne_of
  | 14 => zf || sf_ne_of
  | _  => !zf && !sf_ne_of

/-! ## Scalar ALU (`sail-x86/model/insn_alu.sail:10-53`) -/

inductive SailAluOp where
  | add | or | and | sub | xor | cmp
deriving DecidableEq, Repr

/-- `alu_compute` (`sail-x86/model/insn_alu.sail:10-53`): returns `(result, flags, writeBack)`. -/
def sailAluCompute (op : SailAluOp) (a b : W64) : W64 × SailFlags × Bool :=
  match op with
  | .add => let r := a + b; (r, sailFlagsAdd r a b, true)
  | .or  => let r := a ||| b; (r, sailFlagsLogic r, true)
  | .and => let r := a &&& b; (r, sailFlagsLogic r, true)
  | .sub => let r := a - b; (r, sailFlagsSub r a b, true)
  | .xor => let r := a ^^^ b; (r, sailFlagsLogic r, true)
  | .cmp => let r := a - b; (r, sailFlagsSub r a b, false)

/-! ## Unary NOT and Rotates ROL/ROR (`sail-x86/model/insn_groups.sail:163-174, 390-427`) -/

/-- `dispatch_group3` reg_field=2 (`sail-x86/model/insn_groups.sail:173-174`):
`v(dest) = ~(x)`, flags unaffected. -/
def sailNot (a : W64) (f : SailFlags) : W64 × SailFlags := (~~~a, f)

/-- `exec_rol` (`sail-x86/model/insn_groups.sail:390-408`) for 64-bit operand with nonzero masked count. -/
def sailExecRol (a : W64) (countRaw : BitVec 8) (f : SailFlags) : W64 × SailFlags :=
  let count := countRaw.toNat % 64
  if count = 0 then (a, f)
  else
    let result := a.rotateLeft (count % 64)
    let newCF := result.getLsbD 0
    let newOF := if count = 1 then some (result.getLsbD 63 != newCF) else none
    (result, { f with cf := some newCF, of := newOF })

/-- `exec_ror` (`sail-x86/model/insn_groups.sail:410-427`) for 64-bit operand with nonzero masked count. -/
def sailExecRor (a : W64) (countRaw : BitVec 8) (f : SailFlags) : W64 × SailFlags :=
  let count := countRaw.toNat % 64
  if count = 0 then (a, f)
  else
    let result := a.rotateRight (count % 64)
    let newCF := result.getLsbD 63
    let newOF := if count = 1 then some (result.getLsbD 63 != result.getLsbD 62) else none
    (result, { f with cf := some newCF, of := newOF })

/-! ## Baseline data movement & control
(`sail-x86/model/insn_dispatch.sail:1091-1117, 1391-1435, 1476, 1754, 1829`,
 `sail-x86/model/insn_baseline.sail:1417, 1736-1746`) -/

/-- `MOV r/m64, r64/imm` (`insn_dispatch.sail:1391-1415, 1829`): copies 64-bit value, flags unchanged. -/
def sailMov (srcVal : W64) (f : SailFlags) : W64 × SailFlags := (srcVal, f)

/-- `LEA r64, m` (`insn_dispatch.sail:1426-1435`): writes 64-bit effective address, flags unchanged. -/
def sailLea (effAddr : W64) (f : SailFlags) : W64 × SailFlags := (effAddr, f)

/-- `Jcc rel32` (`insn_baseline.sail:1736-1746`):
if `eval_cc(cc) == 1` then `next_rip = decode_pos + offset` else fallthrough `decode_pos`. -/
def sailJcc (cc : Nat) (cf pf zf sf of_ : Bool) (decodePos offset : W64) : W64 :=
  if sailEvalCC cc cf pf zf sf of_ then decodePos + offset else decodePos

/-- `PUSH r64` (`insn_dispatch.sail:1091-1103`): `RSP' = RSP - 8`, store `val` at `RSP'`, flags unchanged. -/
def sailPush (rsp val : W64) : W64 × W64 := (rsp - 8, val)

/-- `POP r64` (`insn_dispatch.sail:1105-1117`): load from `RSP`, `RSP' = RSP + 8`, flags unchanged. -/
def sailPop (rsp loaded : W64) : W64 × W64 := (rsp + 8, loaded)

/-- `RET near` (`insn_dispatch.sail:1754-1762`): pop return address from `RSP`, `RSP' = RSP + 8`, `RIP' = loaded`. -/
def sailRet (rsp loaded : W64) : W64 × W64 := (rsp + 8, loaded)

/-- `NOP` (`insn_dispatch.sail:1476`, `insn_baseline.sail:1417`): state unchanged except `RIP = next`. -/
def sailNop (next : W64) : W64 := next

/-! ## AVX-512 EVEX operations
(`sail-x86/model/insn_evex_imm.sail:64-71, 763-790`,
 `sail-x86/model/insn_evex_int.sail:160-211, 428-452`,
 `sail-x86/model/insn_evex.sail:195-204, 338-360`) -/

/-- `vpternlog` (`sail-x86/model/insn_evex_imm.sail:64-71`):
For each bit position `i ∈ 0..l-1`, `r[i] = imm[4*a[i] + 2*b[i] + c[i]]`. -/
def sailVpternlogBit (a b c imm : Nat) (i : Nat) : Bool :=
  let ai := if (a >>> i) &&& 1 = 1 then 1 else 0
  let bi := if (b >>> i) &&& 1 = 1 then 1 else 0
  let ci := if (c >>> i) &&& 1 = 1 then 1 else 0
  let idx := 4 * ai + 2 * bi + ci
  ((imm >>> idx) &&& 1) = 1

/-- `VPROLQ` (`sail-x86/model/insn_evex_int.sail:428-452`, digit=1, eb=64, vl=512):
For each 64-bit lane `j ∈ 0..7`, rotates lane `j` left by `count % 64`. -/
def sailVprolqLane (lane : W64) (imm : Nat) : W64 :=
  lane.rotateLeft (imm % 64)

/-- `VPXORQ` (`sail-x86/model/insn_evex_int.sail:207-210`, `insn_evex.sail:338-360`):
Bitwise XOR of two 512-bit vectors (unmasked). -/
def sailVpxorq (a b : W512) : W512 := a ^^^ b

/-- `VMOVDQU64` (`sail-x86/model/insn_evex_int.sail:160-205`):
Unmasked 512-bit vector move (no alignment check for F3 prefix). -/
def sailVmovdqu64 (src : W512) : W512 := src

end SailX86CrossCheck
