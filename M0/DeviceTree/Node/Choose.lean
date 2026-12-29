import M0.DeviceTree.Node.SplitFinish

/-! Compare the first unit-address component against the empty key
component and recover the remaining key iterator from the stack. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

structure View (st : Bytes) (p n : PAddr) : Prop where
  key : read st 0xd00 8 = Find.keyVA
  empty : read st 0xd08 8 = 0
  keep : read st 0xcd8 8 = 0
  width : read st 0xce0 8 = 4
  ptr : read st 0xcc8 8 = p + 8
  left : read st 0xcd0 8 = n - 8
  slice : read st 0xe50 8 = p + 8
  len : read st 0xe58 8 = n - 8
  path : Slash st

theorem view {r : RegMap} {st : Bytes} {p n : PAddr} (h : Utf8 r st p n) (s : Slash st) :
    View (Unit.finalStack r st p n) p n := by
  constructor
  all_goals
    simp (disch := decide +kernel) only [Unit.finalStack, Unit.lastStack, Unit.stack, Unit.spill,
      splitFrame, matchedStack, nextStack, read_write, read_away, h.key, h.empty]
  exact s

theorem topAddr (r : RegMap) (k : BitVec 12) (va : PAddr) (sp : r.get 2 = KA.sp - 0x3340 := by rfl)
    (h : KA.sp - 0x3340 + BitVec.signExtend 64 k = va := by decide +kernel) :
    effective r 2 k = va := by rw [effective, sp, h]

def compareKey (r : RegMap) :=
  let r := ((r.set 24 0).set 12 0).set 11 Find.keyVA
  (r.set 1 ((rv_pc% KA.nodeFind [196]) + 0x5000)).set 1 (rv_pc% KA.nodeFind [198])

theorem unitCompare (c : Context) (r : RegMap) {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (ptr : p+4 ≠ 0) :
    program.run c.bank (rv_pc% KA.nodeFind [191]) (frame (Unit.returned r p n) st m) 5 =
      some ((rv_pc% KA.nodeFind [198]), frame ((compareKey (Unit.returned r p n)).set 10 0) st m) := by
  have j : program.run c.bank (rv_pc% KA.nodeFind [191]) (frame (Unit.returned r p n) st m) 1 =
      some ((rv_pc% KA.nodeFind [192]), frame (Unit.returned r p n) st m) := by
    rw [one Blocks.nodeFind_at191]
    simp only [sites, Blocks.nodeFind_at191, basic, Option.getD_some]
    have z : bcond .BEQ ((Unit.returned r p n).get 10) ((Unit.returned r p n).get 0) = false := by
      change (p+4 == (0 : PAddr)) = false
      simpa using ptr
    rw [branch .BEQ 10 0 0x76 false (rv_pc% KA.nodeFind [192]) z]
    rfl
  refine Program.chain (n := 4) j ?_
  have k : program.run c.bank (rv_pc% KA.nodeFind [192]) (frame (Unit.returned r p n) st m) 1 =
      some ((rv_pc% KA.nodeFind [194]), frame ((Unit.returned r p n).set 24 0) st m) := by
    rw [one Blocks.nodeFind_at192]
    simp only [sites, Blocks.nodeFind_at192, basic, Option.getD_some]
    rw [stackLoad c .ld 24 2 0x48 (KA.sp - 0x32f8) (rv_pc% KA.nodeFind [193]) 0xd08
        (topAddr (Unit.returned r p n) 0x48 _)]
    simp only [Load.width, Load.extend, v.empty]
    rfl
  refine Program.chain (n := 3) k ?_
  have cmp : program.run c.bank (rv_pc% KA.nodeFind [194]) (frame ((Unit.returned r p n).set 24 0) st m) 1 =
      some (KA.memcmp, frame (compareKey (Unit.returned r p n)) st m) := by
    rw [one Blocks.nodeFind_at194]
    simp only [sites, Blocks.nodeFind_at194, basic, Option.getD_some]
    rw [core (rv_pc% KA.nodeFind [195]) 12 0,
        stackLoad c .ld 11 2 0x40 (KA.sp - 0x3300) (rv_pc% KA.nodeFind [196]) 0xd00
          (topAddr (((Unit.returned r p n).set 24 0).set 12 0) 0x40 _)]
    simp only [Load.width, Load.extend, v.key]
    rfl
  refine Program.chain (n := 2) cmp ?_
  kernel_rfl

def selected (r : RegMap) :=
  let r := ((compareKey r).set 10 0).set 11 0
  (r.set 10 0).set 13 4

theorem choose (c : Context) (r : RegMap) {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (ptr : p+4 ≠ 0) :
    program.run c.bank (rv_pc% KA.nodeFind [191]) (frame (Unit.returned r p n) st m) 7 =
      some ((rv_pc% KA.nodeFind [207]), frame (selected (Unit.returned r p n)) st m) := by
  refine Program.chain (n := 2) (unitCompare c r m v ptr) ?_
  have j : program.run c.bank (rv_pc% KA.nodeFind [198])
      (frame ((compareKey (Unit.returned r p n)).set 10 0) st m) 1 =
      some ((rv_pc% KA.nodeFind [226]), frame (((compareKey (Unit.returned r p n)).set 10 0).set 11 0) st m) := by
    rw [one Blocks.nodeFind_at198]
    simp only [sites, Blocks.nodeFind_at198, basic, Option.getD_some]
    rw [stackLoad c .ld 11 2 0x18 (KA.sp - 0x3328) (rv_pc% KA.nodeFind [199]) 0xcd8
        (topAddr ((compareKey (Unit.returned r p n)).set 10 0) 0x18 _)]
    simp only [Load.width, Load.extend, v.keep]
    rfl
  refine Program.chain (n := 1) j ?_
  rw [one Blocks.nodeFind_at226]
  simp only [sites, Blocks.nodeFind_at226, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [227]) 10 0,
      stackLoad c .ld 13 2 0x20 (KA.sp - 0x3320) (rv_pc% KA.nodeFind [228]) 0xce0
        (topAddr ((((compareKey (Unit.returned r p n)).set 10 0).set 11 0).set 10 0) 0x20 _)]
  simp only [Load.width, Load.extend, v.width]
  rfl

end M0.Runtime.Node
