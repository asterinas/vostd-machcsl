import M0.DeviceTree.Node.Trim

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
    read (write st i 8 v) i 8 = v := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj, write, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem read_other (st : Bytes) (i k : Nat) (v : PAddr)
    (h : i + 8 ≤ k ∨ k + 8 ≤ i) :
    read (write st i 8 v) k 8 = read st k 8 := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj, write, ite_eq_right (by omega), nth_read _ _ _ _ hj]

def callUtf (r : RegMap) (p : PAddr) :=
  let r := ((r.set 12 0).set 10 (KA.sp - 0x32a0)).set 11 (p+4)
  (r.set 1 (KA.nodeFind + 0x122 + 0x3000)).set 1 (KA.nodeFind + 0x12a)

def callStack (st : Bytes) :=
  write (write st 0xd08 8 0) 0xd00 8 Find.keyVA

theorem startUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    let s := nameRegs (saved r) p n
    program.run c.bank (KA.nodeFind + 0x116) (frame s st m) 1 =
      some (KA.fromUtf8, frame (callUtf s p) (callStack st) m) := by
  dsimp only
  have a : effective (nameRegs (saved r) p n) 2 0x48 = KA.sp - 0x32f8 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x48#12) = _
    decide +kernel
  have b : effective (nameRegs (saved r) p n) 2 0x40 = KA.sp - 0x3300 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x40#12) = _
    decide +kernel
  have frameTop : applyWord (· + ·) (KA.sp - 0x3340) 0xa0 = KA.sp - 0x32a0 := by decide +kernel
  rw [one Blocks.b537]
  simp only [sites, Blocks.b537, basic, Option.getD_some]
  rw [stackStore c .sd 2 11 0x48 (KA.sp - 0x32f8) (KA.nodeFind + 0x118) 0xd08 a,
      stackStore c .sd 2 10 0x40 (KA.sp - 0x3300) (KA.nodeFind + 0x11a) 0xd00 b,
      core (KA.nodeFind + 0x11e) 12 0, core (KA.nodeFind + 0x120) 10 (applyWord (· + ·) (KA.sp - 0x3340) 0xa0), frameTop,
      core (KA.nodeFind + 0x122) 11 (applyWord (· + ·) 0 (p+4)),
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
      some (KA.fromUtf8 + 0x1dc, frame (push (callUtf r p)) (spill r st) m) := by
  have first : applyWord (· + ·) (r.get 2) (-0x60) = KA.sp - 0x33a0 := by
    rw [sp]
    decide +kernel
  rw [one Blocks.b628]
  simp only [sites, Blocks.b628, basic, Option.getD_some]
  rw [core (KA.fromUtf8 + 2) 2 (applyWord (· + ·) (r.get 2) (-0x60)), first]
  change Early.run _ (frame (push (callUtf r p)) _ m) _ _ = _
  rw [stackStore c .sd 2 8 0x58 (KA.sp - 0x3348) (KA.fromUtf8 + 0x4) 0xcb8
        (stackEA (callUtf r p) 0x58 (KA.sp - 0x3348)),
      stackStore c .sd 2 9 0x50 (KA.sp - 0x3350) (KA.fromUtf8 + 0x6) 0xcb0
        (stackEA (callUtf r p) 0x50 (KA.sp - 0x3350)),
      stackStore c .sd 2 18 0x48 (KA.sp - 0x3358) (KA.fromUtf8 + 0x8) 0xca8
        (stackEA (callUtf r p) 0x48 (KA.sp - 0x3358)),
      stackStore c .sd 2 19 0x40 (KA.sp - 0x3360) (KA.fromUtf8 + 0xa) 0xca0
        (stackEA (callUtf r p) 0x40 (KA.sp - 0x3360)),
      stackStore c .sd 2 20 0x38 (KA.sp - 0x3368) (KA.fromUtf8 + 0xc) 0xc98
        (stackEA (callUtf r p) 0x38 (KA.sp - 0x3368)),
      stackStore c .sd 2 21 0x30 (KA.sp - 0x3370) (KA.fromUtf8 + 0xe) 0xc90
        (stackEA (callUtf r p) 0x30 (KA.sp - 0x3370)),
      stackStore c .sd 2 22 0x28 (KA.sp - 0x3378) (KA.fromUtf8 + 0x10) 0xc88
        (stackEA (callUtf r p) 0x28 (KA.sp - 0x3378)),
      stackStore c .sd 2 23 0x20 (KA.sp - 0x3380) (KA.fromUtf8 + 0x12) 0xc80
        (stackEA (callUtf r p) 0x20 (KA.sp - 0x3380)),
      stackStore c .sd 2 24 0x18 (KA.sp - 0x3388) (KA.fromUtf8 + 0x14) 0xc78
        (stackEA (callUtf r p) 0x18 (KA.sp - 0x3388)),
      stackStore c .sd 2 25 0x10 (KA.sp - 0x3390) (KA.fromUtf8 + 0x16) 0xc70
        (stackEA (callUtf r p) 0x10 (KA.sp - 0x3390)),
      stackStore c .sd 2 26 0x8 (KA.sp - 0x3398) (KA.fromUtf8 + 0x18) 0xc68
        (stackEA (callUtf r p) 0x8 (KA.sp - 0x3398)),
      stackStore c .sd 2 27 0x0 (KA.sp - 0x33a0) (KA.fromUtf8 + 0x1a) 0xc60
        (stackEA (callUtf r p) 0x0 (KA.sp - 0x33a0))]
  rfl

def body (st : Bytes) (p : PAddr) :=
  write (write st 0xd68 8 (p+4)) 0xd70 8 0

def endRegs (r : RegMap) (p : PAddr) := (push (callUtf r p)).set 13 0

theorem shortUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p : PAddr) :
    program.run c.bank (KA.fromUtf8 + 0x1dc) (frame (push (callUtf r p)) st m) 1 =
      some (KA.fromUtf8 + 0x1fe, frame (endRegs r p) (body st p) m) := by
  have a : effective (endRegs r p) 10 8 = KA.sp - 0x3298 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (8#12) = _
    decide +kernel
  have b : effective (endRegs r p) 10 16 = KA.sp - 0x3290 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (16#12) = _
    decide +kernel
  rw [one Blocks.b643]
  simp only [sites, Blocks.b643, basic, Option.getD_some]
  rw [core (KA.fromUtf8 + 0x1de) 13 0]
  change Early.run _ (frame (endRegs r p) st m) _ _ = _
  rw [stackStore c .sd 10 11 8 (KA.sp - 0x3298) (KA.fromUtf8 + 0x1e0) 0xd68 a,
      stackStore c .sd 10 12 16 (KA.sp - 0x3290) (KA.fromUtf8 + 0x1e2) 0xd70 b]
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
    program.run c.bank (KA.fromUtf8 + 0x1fe) (frame (endRegs r p) (body (spill r st) p) m) 1 =
      some (KA.nodeFind + 0x12a, frame (restored r p) (packet r st p) m) := by
  have a : effective (endRegs r p) 10 0 = KA.sp - 0x32a0 := by
    change KA.sp - 0x32a0 + BitVec.signExtend 64 (0#12) = _
    decide +kernel
  rw [one Blocks.b644]
  simp only [sites, Blocks.b644, basic, Option.getD_some]
  rw [stackStore c .sd 10 13 0 (KA.sp - 0x32a0) (KA.fromUtf8 + 0x200) 0xd60 a]
  change Early.run _ (frame (endRegs r p) (packet r st p) m) _ _ = _
  rw [reload c 8 0x58 (KA.sp - 0x3348) (KA.fromUtf8 + 0x202) 0xcb8,
      reload c 9 0x50 (KA.sp - 0x3350) (KA.fromUtf8 + 0x204) 0xcb0,
      reload c 18 0x48 (KA.sp - 0x3358) (KA.fromUtf8 + 0x206) 0xca8,
      reload c 19 0x40 (KA.sp - 0x3360) (KA.fromUtf8 + 0x208) 0xca0,
      reload c 20 0x38 (KA.sp - 0x3368) (KA.fromUtf8 + 0x20a) 0xc98,
      reload c 21 0x30 (KA.sp - 0x3370) (KA.fromUtf8 + 0x20c) 0xc90,
      reload c 22 0x28 (KA.sp - 0x3378) (KA.fromUtf8 + 0x20e) 0xc88,
      reload c 23 0x20 (KA.sp - 0x3380) (KA.fromUtf8 + 0x210) 0xc80,
      reload c 24 0x18 (KA.sp - 0x3388) (KA.fromUtf8 + 0x212) 0xc78,
      reload c 25 0x10 (KA.sp - 0x3390) (KA.fromUtf8 + 0x214) 0xc70,
      reload c 26 0x8 (KA.sp - 0x3398) (KA.fromUtf8 + 0x216) 0xc68,
      reload c 27 0x0 (KA.sp - 0x33a0) (KA.fromUtf8 + 0x218) 0xc60]
  have top : applyWord (· + ·) (KA.sp - 0x33a0) 0x60 = KA.sp - 0x3340 := by decide +kernel
  rw [core (KA.fromUtf8 + 0x21a) 2 (applyWord (· + ·) (KA.sp - 0x33a0) 0x60), top]
  rfl

theorem okUtf (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p : PAddr) :
    program.run c.bank (KA.nodeFind + 0x12a) (frame (restored r p) (packet r st p) m) 1 =
      some (KA.nodeFind + 0x130, frame ((restored r p).set 10 0) (packet r st p) m) := by
  have a : effective (restored r p) 2 0xa0 = KA.sp - 0x32a0 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xa0#12) = _
    decide +kernel
  rw [one Blocks.b538]
  simp only [sites, Blocks.b538, basic, Option.getD_some]
  rw [stackLoad c .ld 10 2 0xa0 (KA.sp - 0x32a0) (KA.nodeFind + 0x12c) 0xd60 a]
  simp only [Load.extend, Load.width, packet, read_write]
  rfl

private theorem facts (r : RegMap) (st : Bytes) (p n : PAddr) :
    let t := nameRegs (saved r) p n
    Utf8 ((restored t p).set 10 0) (packet t (callStack st) p) p n := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide +kernel) only [packet, body, spill, callStack, read_write, read_other]

theorem utf8 (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    ∃ r' st', program.run c.bank (KA.nodeFind + 0x116) (frame (nameRegs (saved r) p n) st m) 5 =
      some (KA.nodeFind + 0x130, frame r' st' m) ∧ Utf8 r' st' p n ∧ (Slash st → Slash st') ∧
      r'.get 8 = r.get 8 := by
  let t := nameRegs (saved r) p n
  have a := startUtf c r st m p n
  have b := saveUtf c t (callStack st) m p rfl
  have d := shortUtf c t (spill t (callStack st)) m p
  have e := popUtf c t (callStack st) m p
  have f := okUtf c t (callStack st) m p
  exact ⟨_, _, Program.chain (Program.chain (Program.chain (Program.chain a b) d) e) f, facts r st p n, (fun h => h), rfl⟩

end M0.Runtime.Node
