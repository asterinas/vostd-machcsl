import M0.DeviceTree.Node.Iterator

/-! The split iterator sees the empty root name. The empty result is
returned once, and the iterator's finished flag becomes true. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem read_away (st : Bytes) (i w k : Nat) (v : BitVec (8 * w))
    (h : i + w ≤ k ∨ k + 8 ≤ i) :
    read (write st i w v) k 8 = read st k 8 :=
  readDisjoint st i w k 8 v h

namespace Unit

def spill (r : RegMap) (st : Bytes) :=
  let st := write st 0xcb8 8 (r.get 1)
  let st := write st 0xcb0 8 (r.get 8)
  let st := write st 0xca8 8 (r.get 9)
  let st := write st 0xca0 8 (r.get 18)
  let st := write st 0xc98 8 (r.get 19)
  let st := write st 0xc90 8 (r.get 20)
  let st := write st 0xc88 8 (r.get 21)
  let st := write st 0xc80 8 (r.get 22)
  let st := write st 0xc78 8 (r.get 23)
  let st := write st 0xc70 8 (r.get 24)
  let st := write st 0xc68 8 (r.get 25)
  write st 0xc60 8 (r.get 26)

private theorem stackEA (r : RegMap) (k : BitVec 12) (va : PAddr)
    (h : KA.sp - 0x33a0 + BitVec.signExtend 64 k = va := by decide +kernel) :
    effective (push r) 2 k = va := h

def enter (r : RegMap) (p n : PAddr) := (push (splitRegs r p n)).set 8 (KA.sp - 0x32a0)
def entry (r : RegMap) (p n : PAddr) := (enter r p n).set 10 0

def stack (r : RegMap) (st : Bytes) (p n : PAddr) :=
  spill (push (splitRegs r p n)) (splitFrame st p n)

theorem save (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank KA.splitNext (frame (splitRegs r p n) (splitFrame st p n) m) 1 =
      some ((rv_pc% KA.splitNext [18]), frame (entry r p n) (stack r st p n) m) := by
  have e : effective (enter r p n) 10 0x41 = KA.sp - 0x325f := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x41#12) = _
    decide +kernel
  have first : applyWord (· + ·) (KA.sp - 0x3340) (-0x60) = KA.sp - 0x33a0 := by decide +kernel
  rw [one Blocks.splitNext_at0]
  simp only [sites, Blocks.splitNext_at0, basic, Option.getD_some]
  rw [core (rv_pc% KA.splitNext [1]) 2 (applyWord (· + ·) (KA.sp - 0x3340) (-0x60)), first]
  change Early.run _ (frame (push (splitRegs r p n)) _ m) _ _ = _
  rw [stackStore c .sd 2 1 0x58 (KA.sp - 0x3348) (rv_pc% KA.splitNext [2]) 0xcb8
        (stackEA (splitRegs r p n) 0x58 (KA.sp - 0x3348)),
      stackStore c .sd 2 8 0x50 (KA.sp - 0x3350) (rv_pc% KA.splitNext [3]) 0xcb0
        (stackEA (splitRegs r p n) 0x50 (KA.sp - 0x3350)),
      stackStore c .sd 2 9 0x48 (KA.sp - 0x3358) (rv_pc% KA.splitNext [4]) 0xca8
        (stackEA (splitRegs r p n) 0x48 (KA.sp - 0x3358)),
      stackStore c .sd 2 18 0x40 (KA.sp - 0x3360) (rv_pc% KA.splitNext [5]) 0xca0
        (stackEA (splitRegs r p n) 0x40 (KA.sp - 0x3360)),
      stackStore c .sd 2 19 0x38 (KA.sp - 0x3368) (rv_pc% KA.splitNext [6]) 0xc98
        (stackEA (splitRegs r p n) 0x38 (KA.sp - 0x3368)),
      stackStore c .sd 2 20 0x30 (KA.sp - 0x3370) (rv_pc% KA.splitNext [7]) 0xc90
        (stackEA (splitRegs r p n) 0x30 (KA.sp - 0x3370)),
      stackStore c .sd 2 21 0x28 (KA.sp - 0x3378) (rv_pc% KA.splitNext [8]) 0xc88
        (stackEA (splitRegs r p n) 0x28 (KA.sp - 0x3378)),
      stackStore c .sd 2 22 0x20 (KA.sp - 0x3380) (rv_pc% KA.splitNext [9]) 0xc80
        (stackEA (splitRegs r p n) 0x20 (KA.sp - 0x3380)),
      stackStore c .sd 2 23 0x18 (KA.sp - 0x3388) (rv_pc% KA.splitNext [10]) 0xc78
        (stackEA (splitRegs r p n) 0x18 (KA.sp - 0x3388)),
      stackStore c .sd 2 24 0x10 (KA.sp - 0x3390) (rv_pc% KA.splitNext [11]) 0xc70
        (stackEA (splitRegs r p n) 0x10 (KA.sp - 0x3390)),
      stackStore c .sd 2 25 0x8 (KA.sp - 0x3398) (rv_pc% KA.splitNext [12]) 0xc68
        (stackEA (splitRegs r p n) 0x8 (KA.sp - 0x3398)),
      stackStore c .sd 2 26 0x0 (KA.sp - 0x33a0) (rv_pc% KA.splitNext [13]) 0xc60
        (stackEA (splitRegs r p n) 0x0 (KA.sp - 0x33a0))]
  rw [core (rv_pc% KA.splitNext [14]) 8 (applyWord (· + ·) 0 (KA.sp - 0x32a0)),
      show applyWord (· + ·) 0 (KA.sp - 0x32a0) = KA.sp - 0x32a0 by simp [applyWord_eq]]
  simp only [Store.width, Store.value]
  change Early.run _ (frame (enter r p n) (stack r st p n) m) _ _ = _
  rw [stackLoad c .lbu 10 10 0x41 (KA.sp - 0x325f) (rv_pc% KA.splitNext [15]) 0xda1 e]
  have z : Load.lbu.extend (read (stack r st p n) 0xda1 Load.lbu.width) = 0 := by kernel_rfl
  rw [z]
  rfl

private def a1 (r : RegMap) (p n : PAddr) := (entry r p n).set 21 0
private def a2 (r : RegMap) (p n : PAddr) := (a1 r p n).set 22 0
private def a3 (r : RegMap) (p n : PAddr) := (a2 r p n).set 23 0

def beginSearch (r : RegMap) (p n : PAddr) :=
  let r := (a3 r p n).set 20 (p+4)
  ((r.set 10 0).set 11 0).set 10 0

theorem loadView (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank (rv_pc% KA.splitNext [18]) (frame (entry r p n) (stack r st p n) m) 1 =
      some ((rv_pc% KA.splitNext [26]), frame (beginSearch r p n) (stack r st p n) m) := by
  have e0 : effective (entry r p n) 8 0x18 = KA.sp - 0x3288 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x18#12) = _
    decide +kernel
  have v0 : read (stack r st p n) 0xd78 8 = 0 := by
    simp (disch := decide +kernel) only [stack, spill, splitFrame, read_write, read_away]
  have e1 : effective (a1 r p n) 8 0x20 = KA.sp - 0x3280 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x20#12) = _
    decide +kernel
  have v1 : read (stack r st p n) 0xd80 8 = 0 := by
    simp (disch := decide +kernel) only [stack, spill, splitFrame, read_write, read_away]
  have e2 : effective (a2 r p n) 8 0x28 = KA.sp - 0x3278 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x28#12) = _
    decide +kernel
  have v2 : read (stack r st p n) 0xd88 8 = 0 := by
    simp (disch := decide +kernel) only [stack, spill, splitFrame, read_write, read_away]
  have e3 : effective (a3 r p n) 8 0x10 = KA.sp - 0x3290 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x10#12) = _
    decide +kernel
  have v3 : read (stack r st p n) 0xd70 8 = p+4 := by
    simp (disch := decide +kernel) only [stack, spill, splitFrame, read_write, read_away]
  rw [one Blocks.splitNext_at18]
  simp only [sites, Blocks.splitNext_at18, basic, Option.getD_some]
  rw [stackLoad c .ld 21 8 0x18 (KA.sp - 0x3288) (rv_pc% KA.splitNext [19]) 0xd78 e0]
  simp only [Load.width, Load.extend, v0]
  change Early.run _ (frame (a1 r p n) _ m) _ _ = _
  rw [stackLoad c .ld 22 8 0x20 (KA.sp - 0x3280) (rv_pc% KA.splitNext [20]) 0xd80 e1]
  simp only [Load.width, Load.extend, v1]
  change Early.run _ (frame (a2 r p n) _ m) _ _ = _
  rw [stackLoad c .ld 23 8 0x28 (KA.sp - 0x3278) (rv_pc% KA.splitNext [21]) 0xd88 e2]
  simp only [Load.width, Load.extend, v2]
  change Early.run _ (frame (a3 r p n) _ m) _ _ = _
  rw [stackLoad c .ld 20 8 0x10 (KA.sp - 0x3290) (rv_pc% KA.splitNext [22]) 0xd70 e3]
  simp only [Load.width, Load.extend, v3]
  rfl

def loaded (r : RegMap) (p n : PAddr) :=
  let r := (beginSearch r p n).set 9 1
  (r.set 18 (KA.sp - 0x3270)).set 10 (KA.sp - 0x326f)

def search (r : RegMap) (p n : PAddr) :=
  (((loaded r p n).set 19 64).set 24 0).set 25 15

def skip (r : RegMap) (p n : PAddr) :=
  ((search r p n).set 12 0).set 11 (p+4)

theorem skipLoop (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank (rv_pc% KA.splitNext [26]) (frame (beginSearch r p n) (stack r st p n) m) 3 =
      some ((rv_pc% KA.splitNext [73]), frame (skip r p n) (stack r st p n) m) := by
  have e : effective (beginSearch r p n) 8 0x38 = KA.sp - 0x3268 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x38#12) = _
    decide +kernel
  have f : effective (loaded r p n) 10 (-1) = KA.sp - 0x3270 := by
    change KA.sp - 0x326f + BitVec.signExtend 64 (-1#12) = _
    decide +kernel
  have h : program.run c.bank (rv_pc% KA.splitNext [26])
      (frame (beginSearch r p n) (stack r st p n) m) 1 =
      some ((rv_pc% KA.splitNext [34]), frame (search r p n) (stack r st p n) m) := by
    rw [one Blocks.splitNext_at26]
    simp only [sites, Blocks.splitNext_at26, basic, Option.getD_some]
    have len : Load.lbu.extend (read (stack r st p n) 0xd98 Load.lbu.width) = 1 := by kernel_rfl
    rw [stackLoad c .lbu 9 8 0x38 (KA.sp - 0x3268) (rv_pc% KA.splitNext [27]) 0xd98 e, len,
        core (rv_pc% KA.splitNext [28]) 18 (KA.sp - 0x3270),
        core (rv_pc% KA.splitNext [29]) 10 (KA.sp - 0x326f)]
    change Early.run _ (frame (loaded r p n) _ m) _ _ = _
    have byte : Load.lbu.extend (read (stack r st p n) 0xd90 Load.lbu.width) = 64 := by kernel_rfl
    rw [stackLoad c .lbu 19 10 (-1) (KA.sp - 0x3270) (rv_pc% KA.splitNext [30]) 0xd90 f, byte]
    rfl
  refine Program.chain (n := 2) h ?_
  have b : program.run c.bank (rv_pc% KA.splitNext [34])
      (frame (search r p n) (stack r st p n) m) 1 =
      some ((rv_pc% KA.splitNext [37]), frame (skip r p n) (stack r st p n) m) := by
    rw [one Blocks.splitNext_at34]
    simp only [sites, Blocks.splitNext_at34, basic, Option.getD_some]
    rw [core (rv_pc% KA.splitNext [35]) 12 0, core (rv_pc% KA.splitNext [36]) 11 (applyWord (· + ·) (p+4) 0),
        show applyWord (· + ·) (p+4) 0 = p+4 by simp [applyWord_eq]]
    rfl
  refine Program.chain (n := 1) b ?_
  kernel_rfl

end Unit
end M0.Runtime.Node
