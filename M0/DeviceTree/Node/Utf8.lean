import M0.DeviceTree.Node.Trim
import M0.Runtime.Early.ByteRanges

/-! The empty-name UTF-8 fast path preserves all live slice registers. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

structure Utf8 (r : RegMap) (st : Bytes) (p n : PAddr) : Prop where
  sp : r.get 2 = KA.sp - 0x3340
  slice : r.get 9 = KA.sp - 0x31b0
  zero : r.get 10 = 0
  start : r.get 21 = p
  length : r.get 23 = n
  offset : r.get 25 = 0
  left : r.get 26 = n + (-4)
  limit : r.get 27 = n + (-4)
  tree : r.get 18 = KA.deviceTree
  key : read st 0xd00 8 = Find.keyVA
  empty : read st 0xd08 8 = 0
  addr : read st 0xd68 8 = p + 4
  len : read st 0xd70 8 = 0

theorem read_write (st : Bytes) (i : Nat) (v : PAddr) :
    read (write st i 8 v) i 8 = v :=
  readBack st i 8 v

theorem read_other (st : Bytes) (i k : Nat) (v : PAddr)
    (h : i + 8 ≤ k ∨ k + 8 ≤ i) :
    read (write st i 8 v) k 8 = read st k 8 :=
  readDisjoint st i 8 k 8 v h

def callUtf (r : RegMap) (p : PAddr) :=
  let r := ((r.set 12 0).set 10 (KA.sp - 0x32a0)).set 11 (p+4)
  (r.set 1 ((rv_pc% KA.nodeFind [102]) + 0x3000)).set 1 (rv_pc% KA.nodeFind [104])

def callStack (st : Bytes) :=
  write (write st 0xd08 8 0) 0xd00 8 Find.keyVA

theorem startUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    let s := nameRegs (saved r) p n
    program.run c.bank (rv_pc% KA.nodeFind [97]) (frame s st m) 1 =
      some (KA.fromUtf8, frame (callUtf s p) (callStack st) m) := by
  dsimp only
  have a : effective (nameRegs (saved r) p n) 2 0x48 = KA.sp - 0x32f8 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x48#12) = _
    decide +kernel
  have b : effective (nameRegs (saved r) p n) 2 0x40 = KA.sp - 0x3300 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x40#12) = _
    decide +kernel
  have frameTop : applyWord (· + ·) (KA.sp - 0x3340) 0xa0 = KA.sp - 0x32a0 := by decide +kernel
  rw [one Blocks.nodeFind_at97]
  simp only [sites, Blocks.nodeFind_at97, basic, Option.getD_some]
  rw [stackStore c .sd 2 11 0x48 (KA.sp - 0x32f8) (rv_pc% KA.nodeFind [98]) 0xd08 a,
      stackStore c .sd 2 10 0x40 (KA.sp - 0x3300) (rv_pc% KA.nodeFind [99]) 0xd00 b,
      core (rv_pc% KA.nodeFind [100]) 12 0, core (rv_pc% KA.nodeFind [101]) 10 (applyWord (· + ·) (KA.sp - 0x3340) 0xa0), frameTop,
      core (rv_pc% KA.nodeFind [102]) 11 (applyWord (· + ·) 0 (p+4)),
      show applyWord (· + ·) 0 (p+4) = p+4 by simp [applyWord_eq]]
  rfl

def push (r : RegMap) := r.set 2 (KA.sp - 0x33a0)

def spill (r : RegMap) (st : Bytes) :=
  let st := write st 0xcb8 8 (r.get 8)
  let st := write st 0xcb0 8 (r.get 9)
  let st := write st 0xca8 8 (r.get 18)
  let st := write st 0xca0 8 (r.get 19)
  let st := write st 0xc98 8 (r.get 20)
  let st := write st 0xc90 8 (r.get 21)
  let st := write st 0xc88 8 (r.get 22)
  let st := write st 0xc80 8 (r.get 23)
  let st := write st 0xc78 8 (r.get 24)
  let st := write st 0xc70 8 (r.get 25)
  let st := write st 0xc68 8 (r.get 26)
  write st 0xc60 8 (r.get 27)

private theorem stackEA (r : RegMap) (k : BitVec 12) (va : PAddr)
    (h : KA.sp - 0x33a0 + BitVec.signExtend 64 k = va := by decide +kernel) :
    effective (push r) 2 k = va := h

theorem saveUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p : PAddr)
    (sp : r.get 2 = KA.sp - 0x3340) :
    program.run c.bank KA.fromUtf8 (frame (callUtf r p) st m) 1 =
      some ((rv_pc% KA.fromUtf8 [140]), frame (push (callUtf r p)) (spill r st) m) := by
  have first : applyWord (· + ·) (r.get 2) (-0x60) = KA.sp - 0x33a0 := by
    rw [sp]
    decide +kernel
  rw [one Blocks.fromUtf8_at0]
  simp only [sites, Blocks.fromUtf8_at0, basic, Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [1]) 2 (applyWord (· + ·) (r.get 2) (-0x60)), first]
  change Early.run _ (frame (push (callUtf r p)) _ m) _ _ = _
  rw [stackStore c .sd 2 8 0x58 (KA.sp - 0x3348) (rv_pc% KA.fromUtf8 [2]) 0xcb8
        (stackEA (callUtf r p) 0x58 (KA.sp - 0x3348)),
      stackStore c .sd 2 9 0x50 (KA.sp - 0x3350) (rv_pc% KA.fromUtf8 [3]) 0xcb0
        (stackEA (callUtf r p) 0x50 (KA.sp - 0x3350)),
      stackStore c .sd 2 18 0x48 (KA.sp - 0x3358) (rv_pc% KA.fromUtf8 [4]) 0xca8
        (stackEA (callUtf r p) 0x48 (KA.sp - 0x3358)),
      stackStore c .sd 2 19 0x40 (KA.sp - 0x3360) (rv_pc% KA.fromUtf8 [5]) 0xca0
        (stackEA (callUtf r p) 0x40 (KA.sp - 0x3360)),
      stackStore c .sd 2 20 0x38 (KA.sp - 0x3368) (rv_pc% KA.fromUtf8 [6]) 0xc98
        (stackEA (callUtf r p) 0x38 (KA.sp - 0x3368)),
      stackStore c .sd 2 21 0x30 (KA.sp - 0x3370) (rv_pc% KA.fromUtf8 [7]) 0xc90
        (stackEA (callUtf r p) 0x30 (KA.sp - 0x3370)),
      stackStore c .sd 2 22 0x28 (KA.sp - 0x3378) (rv_pc% KA.fromUtf8 [8]) 0xc88
        (stackEA (callUtf r p) 0x28 (KA.sp - 0x3378)),
      stackStore c .sd 2 23 0x20 (KA.sp - 0x3380) (rv_pc% KA.fromUtf8 [9]) 0xc80
        (stackEA (callUtf r p) 0x20 (KA.sp - 0x3380)),
      stackStore c .sd 2 24 0x18 (KA.sp - 0x3388) (rv_pc% KA.fromUtf8 [10]) 0xc78
        (stackEA (callUtf r p) 0x18 (KA.sp - 0x3388)),
      stackStore c .sd 2 25 0x10 (KA.sp - 0x3390) (rv_pc% KA.fromUtf8 [11]) 0xc70
        (stackEA (callUtf r p) 0x10 (KA.sp - 0x3390)),
      stackStore c .sd 2 26 0x8 (KA.sp - 0x3398) (rv_pc% KA.fromUtf8 [12]) 0xc68
        (stackEA (callUtf r p) 0x8 (KA.sp - 0x3398)),
      stackStore c .sd 2 27 0x0 (KA.sp - 0x33a0) (rv_pc% KA.fromUtf8 [13]) 0xc60
        (stackEA (callUtf r p) 0x0 (KA.sp - 0x33a0))]
  rfl

def body (st : Bytes) (p : PAddr) :=
  write (write st 0xd68 8 (p+4)) 0xd70 8 0

def endRegs (r : RegMap) (p : PAddr) := (push (callUtf r p)).set 13 0

theorem shortUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p : PAddr) :
    program.run c.bank (rv_pc% KA.fromUtf8 [140]) (frame (push (callUtf r p)) st m) 1 =
      some ((rv_pc% KA.fromUtf8 [155]), frame (endRegs r p) (body st p) m) := by
  have a : effective (endRegs r p) 10 8 = KA.sp - 0x3298 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (8#12) = _
    decide +kernel
  have b : effective (endRegs r p) 10 16 = KA.sp - 0x3290 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (16#12) = _
    decide +kernel
  rw [one Blocks.fromUtf8_at140]
  simp only [sites, Blocks.fromUtf8_at140, basic, Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [141]) 13 0]
  change Early.run _ (frame (endRegs r p) st m) _ _ = _
  rw [stackStore c .sd 10 11 8 (KA.sp - 0x3298) (rv_pc% KA.fromUtf8 [142]) 0xd68 a,
      stackStore c .sd 10 12 16 (KA.sp - 0x3290) (rv_pc% KA.fromUtf8 [143]) 0xd70 b]
  rfl

def packet (r : RegMap) (st : Bytes) (p : PAddr) :=
  write (body (spill r st) p) 0xd60 8 0

private theorem reload (c : Context) {i : Site} {ops : List Site} {pc : PAddr}
    {r : RegMap} {p : PAddr} {st : Bytes} {m : Memory}
    (d : Reg) (k : BitVec 12) (va npc : PAddr) (off : Nat)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load .ld d 2 k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide)
    (ea : KA.sp - 0x33a0 + BitVec.signExtend 64 k = va := by decide +kernel)
    (hl : legal va 8 localBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) 8 = true :=
      by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off :=
      by decide +kernel)
    (val : read (packet r st p) off 8 = (endRegs r p).get d := by
      simp (disch := decide +kernel) only [packet, body, spill, read_write, read_other]
      rfl) :
    Early.run pc (frame (endRegs r p) (packet r st p) m) (i :: ops) c.bank =
      Early.run npc (frame (endRegs r p) (packet r st p) m) ops c.bank := by
  have he : effective (endRegs r p) 2 k = va := ea
  rw [stackLoad c .ld d 2 k va npc off he hp ha hn hd hl hc ho]
  have nz : d ≠ 0#5 := by simpa using hd
  simp only [Load.width, Load.extend, val, set_known _ d _ rfl nz]

def restored (r : RegMap) (p : PAddr) :=
  (endRegs r p).set 2 (KA.sp - 0x3340)

theorem popUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p : PAddr) :
    program.run c.bank (rv_pc% KA.fromUtf8 [155]) (frame (endRegs r p) (body (spill r st) p) m) 1 =
      some ((rv_pc% KA.nodeFind [104]), frame (restored r p) (packet r st p) m) := by
  have a : effective (endRegs r p) 10 0 = KA.sp - 0x32a0 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0#12) = _
    decide +kernel
  rw [one Blocks.fromUtf8_at155]
  simp only [sites, Blocks.fromUtf8_at155, basic, Option.getD_some]
  rw [stackStore c .sd 10 13 0 (KA.sp - 0x32a0) (rv_pc% KA.fromUtf8 [156]) 0xd60 a]
  change Early.run _ (frame (endRegs r p) (packet r st p) m) _ _ = _
  rw [reload c 8 0x58 (KA.sp - 0x3348) (rv_pc% KA.fromUtf8 [157]) 0xcb8,
      reload c 9 0x50 (KA.sp - 0x3350) (rv_pc% KA.fromUtf8 [158]) 0xcb0,
      reload c 18 0x48 (KA.sp - 0x3358) (rv_pc% KA.fromUtf8 [159]) 0xca8,
      reload c 19 0x40 (KA.sp - 0x3360) (rv_pc% KA.fromUtf8 [160]) 0xca0,
      reload c 20 0x38 (KA.sp - 0x3368) (rv_pc% KA.fromUtf8 [161]) 0xc98,
      reload c 21 0x30 (KA.sp - 0x3370) (rv_pc% KA.fromUtf8 [162]) 0xc90,
      reload c 22 0x28 (KA.sp - 0x3378) (rv_pc% KA.fromUtf8 [163]) 0xc88,
      reload c 23 0x20 (KA.sp - 0x3380) (rv_pc% KA.fromUtf8 [164]) 0xc80,
      reload c 24 0x18 (KA.sp - 0x3388) (rv_pc% KA.fromUtf8 [165]) 0xc78,
      reload c 25 0x10 (KA.sp - 0x3390) (rv_pc% KA.fromUtf8 [166]) 0xc70,
      reload c 26 0x8 (KA.sp - 0x3398) (rv_pc% KA.fromUtf8 [167]) 0xc68,
      reload c 27 0x0 (KA.sp - 0x33a0) (rv_pc% KA.fromUtf8 [168]) 0xc60]
  have top : applyWord (· + ·) (KA.sp - 0x33a0) 0x60 = KA.sp - 0x3340 := by decide +kernel
  rw [core (rv_pc% KA.fromUtf8 [169]) 2 (applyWord (· + ·) (KA.sp - 0x33a0) 0x60), top]
  rfl

theorem okUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p : PAddr) :
    program.run c.bank (rv_pc% KA.nodeFind [104]) (frame (restored r p) (packet r st p) m) 1 =
      some ((rv_pc% KA.nodeFind [106]), frame ((restored r p).set 10 0) (packet r st p) m) := by
  have a : effective (restored r p) 2 0xa0 = KA.sp - 0x32a0 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xa0#12) = _
    decide +kernel
  rw [one Blocks.nodeFind_at104]
  simp only [sites, Blocks.nodeFind_at104, basic, Option.getD_some]
  rw [stackLoad c .ld 10 2 0xa0 (KA.sp - 0x32a0) (rv_pc% KA.nodeFind [105]) 0xd60 a]
  simp only [Load.extend, Load.width, packet, read_write]
  rfl

private theorem facts (r : RegMap) (st : Bytes) (p n : PAddr) :
    let t := nameRegs (saved r) p n
    Utf8 ((restored t p).set 10 0) (packet t (callStack st) p) p n := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [packet, body, spill, callStack, read_write, read_other]

theorem utf8 (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    ∃ r' st', program.run c.bank (rv_pc% KA.nodeFind [97]) (frame (nameRegs (saved r) p n) st m) 5 =
      some ((rv_pc% KA.nodeFind [106]), frame r' st' m) ∧ Utf8 r' st' p n ∧ (Slash st → Slash st') ∧
      r'.get 8 = r.get 8 := by
  let t := nameRegs (saved r) p n
  have a := startUtf c r st m p n
  have b := saveUtf c t (callStack st) m p rfl
  have d := shortUtf c t (spill t (callStack st)) m p
  have e := popUtf c t (callStack st) m p
  have f := okUtf c t (callStack st) m p
  exact ⟨_, _, Program.chain (Program.chain (Program.chain (Program.chain a b) d) e) f, facts r st p n, (fun h => h), rfl⟩

end M0.Runtime.Node
