import M0.DeviceTree.Node.Choose

/-! Resume the path iterator at "/chosen". The two larger loads read
the substring bounds. Neither the FDT address nor its length is fixed. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

theorem flag {st : Bytes} {i : Nat} (v : BitVec 8) (h : st i = v) :
    Load.lbu.extend (read st i Load.lbu.width) = v.setWidth 64 := by
  simp [Load.width, Load.extend, Early.read, h]

def startPath (r : RegMap) (n : PAddr) :=
  ((selected r).set 10 1).set 26 (n-8)

def validPath (r : RegMap) (n : PAddr) :=
  ((startPath r n).set 11 1).set 10 0

theorem resume (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (sp : r.get 2 = KA.sp - 0x3340) :
    program.run c.bank (KA.nodeFind + 0x242) (frame (selected r) st m) 3 =
      some (KA.nodeFind + 0x254, frame (validPath r n) st m) := by
  have j : program.run c.bank (KA.nodeFind + 0x242) (frame (selected r) st m) 1 =
      some (KA.nodeFind + 0x248, frame (startPath r n) st m) := by
    rw [one Blocks.b557]
    simp only [sites, Blocks.b557, basic, Option.getD_some]
    rw [stackLoad c .ld 10 2 0x50 (KA.sp - 0x32f0) (KA.nodeFind + 0x244) 0xd10
        (topAddr (selected r) 0x50 _ sp)]
    simp only [Load.width, Load.extend, v.path.1]
    rw [stackLoad c .ld 26 2 0x10 (KA.sp - 0x3330) (KA.nodeFind + 0x246) 0xcd0
        (topAddr ((selected r).set 10 1) 0x10 _ sp)]
    simp only [Load.width, Load.extend, v.left]
    rfl
  refine Program.chain (n := 2) j ?_
  have k : program.run c.bank (KA.nodeFind + 0x248) (frame (startPath r n) st m) 1 =
      some (KA.nodeFind + 0x24e, frame ((startPath r n).set 11 1) st m) := by kernel_rfl
  refine Program.chain (n := 1) k ?_
  rw [one Blocks.b559]
  simp only [sites, Blocks.b559, basic, Option.getD_some]
  rw [stackLoad c .lbu 10 2 0x99 (KA.sp - 0x32a7) (KA.nodeFind + 0x252) 0xd59
      (topAddr ((startPath r n).set 11 1) 0x99 _ sp), flag 0 v.path.2.2.2.2.2]
  rfl

def limits (r : RegMap) (n : PAddr) :=
  let r := ((validPath r n).set 22 1).set 10 7
  let r := ((r.set 11 1).set 12 6).set 12 1
  (r.set 11 1).set 11 1

def pathRegs (r : RegMap) (n : PAddr) :=
  let r := ((limits r n).set 11 Find.keyVA).set 24 6
  r.set 22 (Find.keyVA + 1)

def looking (r : RegMap) (n : PAddr) :=
  (((pathRegs r n).set 10 0).set 11 0).set 10 0

def nextToken := KA.nodeFind + 0x2f2

theorem substring (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (sp : r.get 2 = KA.sp - 0x3340) :
    program.run c.bank (KA.nodeFind + 0x254) (frame (validPath r n) st m) 3 =
      some (nextToken, frame (looking r n) st m) := by
  have j : program.run c.bank (KA.nodeFind + 0x254) (frame (validPath r n) st m) 1 =
      some (KA.nodeFind + 0x26a, frame (limits r n) st m) := by
    rw [one Blocks.b560]
    simp only [sites, Blocks.b560, basic, Option.getD_some]
    rw [stackLoad c .ld 22 2 0x58 (KA.sp - 0x32e8) (KA.nodeFind + 0x256) 0xd18
        (topAddr (validPath r n) 0x58 _ sp)]
    simp only [Load.width, Load.extend, v.path.2.1]
    rw [stackLoad c .ld 10 2 0x60 (KA.sp - 0x32e0) (KA.nodeFind + 0x258) 0xd20
        (topAddr ((validPath r n).set 22 1) 0x60 _ sp)]
    simp only [Load.width, Load.extend, v.path.2.2.1]
    rw [stackLoad c .lbu 11 2 0x98 (KA.sp - 0x32a8) (KA.nodeFind + 0x25c) 0xd58
        (topAddr (((validPath r n).set 22 1).set 10 7) 0x98 _ sp), flag 1 v.path.2.2.2.2.1]
    rfl
  refine Program.chain (n := 2) j ?_
  have k : program.run c.bank (KA.nodeFind + 0x26a) (frame (limits r n) st m) 1 =
      some (KA.nodeFind + 0x2c8, frame (pathRegs r n) st m) := by
    rw [one Blocks.b561]
    simp only [sites, Blocks.b561, basic, Option.getD_some]
    rw [stackLoad c .ld 11 2 0x68 (KA.sp - 0x32d8) (KA.nodeFind + 0x26c) 0xd28
        (topAddr (limits r n) 0x68 _ sp)]
    simp only [Load.width, Load.extend, v.path.2.2.2.1]
    rfl
  refine Program.chain (n := 1) k ?_
  kernel_rfl

theorem keySuffix (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (sp : r.get 2 = KA.sp - 0x3340) :
    program.run c.bank (KA.nodeFind + 0x242) (frame (selected r) st m) 6 =
      some (nextToken, frame (looking r n) st m) :=
  Program.chain (resume c m v sp) (substring c m v sp)

end M0.Runtime.Node
