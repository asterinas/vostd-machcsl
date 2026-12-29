import M0.DeviceTree.Node.SplitUnit

/-! Recover the iterator's result, restore the saved registers and
return to find_node. The root name pointer remains symbolic. -/

namespace M0.Runtime.Node.Unit
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def lastStack (r : RegMap) (st : Bytes) (p n : PAddr) :=
  write (stack r st p n) 0xd80 8 0

def finalStack (r : RegMap) (st : Bytes) (p n : PAddr) :=
  write (lastStack r st p n) 0xda1 1 1

private def u1 (r : RegMap) (p n : PAddr) := (skip r p n).set 10 0
private def u2 (r : RegMap) (p n : PAddr) := (u1 r p n).set 11 0
private def u3 (r : RegMap) (p n : PAddr) :=
  let r := ((u2 r p n).set 12 1).set 13 0
  ((r.set 13 0).set 12 1).set 13 1

def result (r : RegMap) (p n : PAddr) :=
  let r := ((u3 r p n).set 12 0x8000000000000000).set 20 (p+4)
  ((r.set 12 (-1)).set 11 0).set 10 (p+4)

theorem finish (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank (rv_pc% KA.splitNext [73]) (frame (skip r p n) (stack r st p n) m) 1 =
      some ((rv_pc% KA.splitNext [87]), frame (result r p n) (finalStack r st p n) m) := by
  have e0 : effective (skip r p n) 8 0x20 = KA.sp - 0x3280 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x20#12) = _
    decide +kernel
  have e1 : effective (skip r p n) 8 0x0 = KA.sp - 0x32a0 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x0#12) = _
    decide +kernel
  have e2 : effective (u1 r p n) 8 0x8 = KA.sp - 0x3298 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x8#12) = _
    decide +kernel
  have e3 : effective (u2 r p n) 8 0x40 = KA.sp - 0x3260 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x40#12) = _
    decide +kernel
  have e4 : effective (u3 r p n) 8 0x41 = KA.sp - 0x325f := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0x41#12) = _
    decide +kernel
  have start : read (lastStack r st p n) 0xd60 8 = 0 := by
    simp (disch := decide +kernel) only [lastStack, stack, spill, splitFrame, read_write, read_away]
  have stop : read (lastStack r st p n) 0xd68 8 = 0 := by
    simp (disch := decide +kernel) only [lastStack, stack, spill, splitFrame, read_write, read_away]
  have last : Load.lbu.extend (read (lastStack r st p n) 0xda0 Load.lbu.width) = 1 := by kernel_rfl
  rw [one Blocks.splitNext_at73]
  simp only [sites, Blocks.splitNext_at73, basic, Option.getD_some]
  rw [stackStore c .sd 8 23 0x20 (KA.sp - 0x3280) (rv_pc% KA.splitNext [74]) 0xd80 e0]
  change Early.run _ (frame _ (lastStack r st p n) m) _ _ = _
  rw [stackLoad c .ld 10 8 0 (KA.sp - 0x32a0) (rv_pc% KA.splitNext [75]) 0xd60 e1]
  simp only [Load.width, Load.extend, start]
  change Early.run _ (frame (u1 r p n) _ m) _ _ = _
  rw [stackLoad c .ld 11 8 8 (KA.sp - 0x3298) (rv_pc% KA.splitNext [76]) 0xd68 e2]
  simp only [Load.width, Load.extend, stop]
  change Early.run _ (frame (u2 r p n) _ m) _ _ = _
  rw [stackLoad c .lbu 12 8 0x40 (KA.sp - 0x3260) (rv_pc% KA.splitNext [77]) 0xda0 e3, last,
      core (rv_pc% KA.splitNext [78]) 13 0, core (rv_pc% KA.splitNext [79]) 13 0,
      core (rv_pc% KA.splitNext [80]) 12 1, core (rv_pc% KA.splitNext [81]) 13 1]
  change Early.run _ (frame (u3 r p n) _ m) _ _ = _
  rw [stackStore c .sb 8 13 0x41 (KA.sp - 0x325f) (rv_pc% KA.splitNext [82]) 0xda1 e4,
      core (rv_pc% KA.splitNext [83]) 12 0x8000000000000000,
      core (rv_pc% KA.splitNext [84]) 20 (applyWord (· + ·) (p+4) 0),
      show applyWord (· + ·) (p+4) 0 = p+4 by simp [applyWord_eq],
      core (rv_pc% KA.splitNext [85]) 12 (-1), core (rv_pc% KA.splitNext [86]) 11 0,
      core (rv_pc% KA.splitNext [87]) 10 (applyWord (· &&& ·) (-1) (p+4)), mask_eq]
  rfl

private theorem reload (c : Context) {i : Site} {ops : List Site} {pc : PAddr}
    {r : RegMap} {z : RegMap} {p n : PAddr} {st : Bytes} {m : Memory}
    (d : Reg) (k : BitVec 12) (va npc : PAddr) (off : Nat)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load .ld d 2 k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide)
    (ea : KA.sp - 0x33a0 + BitVec.signExtend 64 k = va := by decide +kernel)
    (hl : legal va 8 localBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) 8 = true :=
      by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off :=
      by decide +kernel)
    (sp : z.get 2 = KA.sp - 0x33a0 := by rfl)
    (val : read (finalStack r st p n) off 8 = (push (splitRegs r p n)).get d := by
      simp (disch := decide +kernel) only [finalStack, lastStack, stack, spill, read_write, read_away]) :
    Early.run pc (frame z (finalStack r st p n) m) (i :: ops) c.bank =
      Early.run npc (frame (z.set d ((push (splitRegs r p n)).get d)) (finalStack r st p n) m)
        ops c.bank := by
  have he : effective z 2 k = va := by rw [effective, sp, ea]
  rw [stackLoad c .ld d 2 k va npc off he hp ha hn hd hl hc ho]
  simp only [Load.width, Load.extend, val]

def returned (r : RegMap) (p n : PAddr) :=
  let s := push (splitRegs r p n)
  let z := (result r p n).set 1 (s.get 1)
  let z := z.set 8 (s.get 8)
  let z := z.set 9 (s.get 9)
  let z := z.set 18 (s.get 18)
  let z := z.set 19 (s.get 19)
  let z := z.set 20 (s.get 20)
  let z := z.set 21 (s.get 21)
  let z := z.set 22 (s.get 22)
  let z := z.set 23 (s.get 23)
  let z := z.set 24 (s.get 24)
  let z := z.set 25 (s.get 25)
  let z := z.set 26 (s.get 26)
  z.set 2 (KA.sp - 0x3340)

theorem restore (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank (rv_pc% KA.splitNext [87]) (frame (result r p n) (finalStack r st p n) m) 1 =
      some ((rv_pc% KA.nodeFind [191]), frame (returned r p n) (finalStack r st p n) m) := by
  rw [one Blocks.splitNext_at87]
  simp only [sites, Blocks.splitNext_at87, basic, Option.getD_some]
  rw [reload c 1 0x58 (KA.sp - 0x3348) (rv_pc% KA.splitNext [88]) 0xcb8,
      reload c 8 0x50 (KA.sp - 0x3350) (rv_pc% KA.splitNext [89]) 0xcb0,
      reload c 9 0x48 (KA.sp - 0x3358) (rv_pc% KA.splitNext [90]) 0xca8,
      reload c 18 0x40 (KA.sp - 0x3360) (rv_pc% KA.splitNext [91]) 0xca0,
      reload c 19 0x38 (KA.sp - 0x3368) (rv_pc% KA.splitNext [92]) 0xc98,
      reload c 20 0x30 (KA.sp - 0x3370) (rv_pc% KA.splitNext [93]) 0xc90,
      reload c 21 0x28 (KA.sp - 0x3378) (rv_pc% KA.splitNext [94]) 0xc88,
      reload c 22 0x20 (KA.sp - 0x3380) (rv_pc% KA.splitNext [95]) 0xc80,
      reload c 23 0x18 (KA.sp - 0x3388) (rv_pc% KA.splitNext [96]) 0xc78,
      reload c 24 0x10 (KA.sp - 0x3390) (rv_pc% KA.splitNext [97]) 0xc70,
      reload c 25 0x8 (KA.sp - 0x3398) (rv_pc% KA.splitNext [98]) 0xc68,
      reload c 26 0x0 (KA.sp - 0x33a0) (rv_pc% KA.splitNext [99]) 0xc60]
  have top : applyWord (· + ·) (KA.sp - 0x33a0) 0x60 = KA.sp - 0x3340 := by decide +kernel
  rw [core (rv_pc% KA.splitNext [100]) 2 (applyWord (· + ·) (KA.sp - 0x33a0) 0x60), top]
  rfl

theorem emptyName (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank (rv_pc% KA.nodeFind [174]) (frame (compared r p n) (matchedStack st p n) m) 8 =
      some ((rv_pc% KA.nodeFind [191]), frame (returned r p n) (finalStack r st p n) m) := by
  refine Program.chain (n := 7) (buildIterator c r st m p n) ?_
  refine Program.chain (n := 6) (save c r st m p n) ?_
  refine Program.chain (n := 5) (loadView c r st m p n) ?_
  refine Program.chain (n := 2) (skipLoop c r st m p n) ?_
  exact Program.chain (finish c r st m p n) (restore c r st m p n)

end M0.Runtime.Node.Unit
