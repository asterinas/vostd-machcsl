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
    program.run c.bank (rv_pc% KA.nodeFind [207]) (frame (selected r) st m) 3 =
      some ((rv_pc% KA.nodeFind [214]), frame (validPath r n) st m) := by
  have j : program.run c.bank (rv_pc% KA.nodeFind [207]) (frame (selected r) st m) 1 =
      some ((rv_pc% KA.nodeFind [210]), frame (startPath r n) st m) := by
    rw [one Blocks.nodeFind_at207]
    simp only [sites, Blocks.nodeFind_at207, basic, Option.getD_some]
    rw [stackLoad c .ld 10 2 0x50 (KA.sp - 0x32f0) (rv_pc% KA.nodeFind [208]) 0xd10
        (topAddr (selected r) 0x50 _ sp)]
    simp only [Load.width, Load.extend, v.path.1]
    rw [stackLoad c .ld 26 2 0x10 (KA.sp - 0x3330) (rv_pc% KA.nodeFind [209]) 0xcd0
        (topAddr ((selected r).set 10 1) 0x10 _ sp)]
    simp only [Load.width, Load.extend, v.left]
    rfl
  refine Program.chain (n := 2) j ?_
  have k : program.run c.bank (rv_pc% KA.nodeFind [210]) (frame (startPath r n) st m) 1 =
      some ((rv_pc% KA.nodeFind [212]), frame ((startPath r n).set 11 1) st m) := by kernel_rfl
  refine Program.chain (n := 1) k ?_
  rw [one Blocks.nodeFind_at212]
  simp only [sites, Blocks.nodeFind_at212, basic, Option.getD_some]
  rw [stackLoad c .lbu 10 2 0x99 (KA.sp - 0x32a7) (rv_pc% KA.nodeFind [213]) 0xd59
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

def nextToken := rv_pc% KA.nodeFind [277]

theorem substring (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (sp : r.get 2 = KA.sp - 0x3340) :
    program.run c.bank (rv_pc% KA.nodeFind [214]) (frame (validPath r n) st m) 3 =
      some (nextToken, frame (looking r n) st m) := by
  have j : program.run c.bank (rv_pc% KA.nodeFind [214]) (frame (validPath r n) st m) 1 =
      some ((rv_pc% KA.nodeFind [222]), frame (limits r n) st m) := by
    rw [one Blocks.nodeFind_at214]
    simp only [sites, Blocks.nodeFind_at214, basic, Option.getD_some]
    rw [stackLoad c .ld 22 2 0x58 (KA.sp - 0x32e8) (rv_pc% KA.nodeFind [215]) 0xd18
        (topAddr (validPath r n) 0x58 _ sp)]
    simp only [Load.width, Load.extend, v.path.2.1]
    rw [stackLoad c .ld 10 2 0x60 (KA.sp - 0x32e0) (rv_pc% KA.nodeFind [216]) 0xd20
        (topAddr ((validPath r n).set 22 1) 0x60 _ sp)]
    simp only [Load.width, Load.extend, v.path.2.2.1]
    rw [stackLoad c .lbu 11 2 0x98 (KA.sp - 0x32a8) (rv_pc% KA.nodeFind [217]) 0xd58
        (topAddr (((validPath r n).set 22 1).set 10 7) 0x98 _ sp), flag 1 v.path.2.2.2.2.1]
    rfl
  refine Program.chain (n := 2) j ?_
  have k : program.run c.bank (rv_pc% KA.nodeFind [222]) (frame (limits r n) st m) 1 =
      some ((rv_pc% KA.nodeFind [262]), frame (pathRegs r n) st m) := by
    rw [one Blocks.nodeFind_at222]
    simp only [sites, Blocks.nodeFind_at222, basic, Option.getD_some]
    rw [stackLoad c .ld 11 2 0x68 (KA.sp - 0x32d8) (rv_pc% KA.nodeFind [223]) 0xd28
        (topAddr (limits r n) 0x68 _ sp)]
    simp only [Load.width, Load.extend, v.path.2.2.2.1]
    rfl
  refine Program.chain (n := 1) k ?_
  kernel_rfl

theorem keySuffix (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (v : View st p n) (sp : r.get 2 = KA.sp - 0x3340) :
    program.run c.bank (rv_pc% KA.nodeFind [207]) (frame (selected r) st m) 6 =
      some (nextToken, frame (looking r n) st m) :=
  Program.chain (resume c m v sp) (substring c m v sp)

end M0.Runtime.Node
