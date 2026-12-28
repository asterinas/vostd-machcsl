import M0.DeviceTree.Node.Pad

/-! Advance past the empty root's aligned name and store the new
structure pointer and remaining length in the caller's live slice. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def nextRegs (r : RegMap) (p n : PAddr) : RegMap :=
  let r := ((aligned (rootRegs r p n) p n).set 12 4).set 24 (p+4)
  let r := ((r.set 12 (n-4)).set 17 (-1)).set 10 (n-4)
  (r.set 12 (n-8)).set 10 15

def nextStack (st : Bytes) (p n : PAddr) :=
  let st := write st 0xcf8 8 0
  let st := write (write st 0xcc8 8 (p+8)) 0xe50 8 (p+8)
  let st := write (write st 0xcd0 8 (n-8)) 0xe58 8 (n-8)
  write st 0xce0 8 4

private theorem atStack (r : RegMap) (p n : PAddr) (k : BitVec 12) (va : PAddr)
    (he : KA.sp - 0x3340 + BitVec.signExtend 64 k = va := by decide +kernel) :
    effective (nextRegs r p n) 2 k = va := he

private theorem atSlice (r : RegMap) (p n : PAddr) (k : BitVec 12) (va : PAddr)
    (he : KA.sp - 0x31b0 + BitVec.signExtend 64 k = va := by decide +kernel) :
    effective (nextRegs r p n) 9 k = va := he

theorem advance (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    {p n : PAddr} (h : Utf8 r st p n) :
    program.run c.bank (KA.nodeFind + 0x150)
      (frame (aligned r p n) (write st 0xcf8 8 0) m) 1 =
      some (KA.nodeFind + 0x174, frame (nextRegs r p n) (nextStack st p n) m) := by
  have a : effective ((aligned (rootRegs r p n) p n).set 12 4) 2 0xa8 = KA.sp - 0x3298 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xa8#12) = _
    decide +kernel
  have b : read (write st 0xcf8 8 0) 0xd68 8 = p + 4 := h.addr
  conv => lhs; rw [← rootRegs_eq h]
  rw [one Blocks.b541]
  simp only [sites, Blocks.b541, basic, Option.getD_some]
  rw [core (KA.nodeFind + 0x152) 12 4,
      stackLoad c .ld 24 2 0xa8 (KA.sp - 0x3298) (KA.nodeFind + 0x154) 0xd68 a]
  simp only [Load.extend, Load.width, b]
  rw [core (KA.nodeFind + 0x158) 12 (applyWord (· - ·) n 4), applyWord_eq,
      core (KA.nodeFind + 0x15c) 17 (-1),
      core (KA.nodeFind + 0x160) 10 (applyWord (· - ·) (n-4) 0),
      show applyWord (· - ·) (n-4) 0 = n-4 by simp [applyWord_eq],
      core (KA.nodeFind + 0x164) 12 (applyWord (· + ·) (n-4) (-4)),
      show applyWord (· + ·) (n-4) (-4) = n-8 by rw [applyWord_eq, ← BitVec.sub_eq_add_neg, BitVec.sub_sub]; rfl,
      core (KA.nodeFind + 0x166) 10 15]
  change Early.run _ (frame (nextRegs r p n) _ m) _ _ = _
  rw [stackStore c .sd 2 13 8 (KA.sp - 0x3338) (KA.nodeFind + 0x168) 0xcc8
        (atStack r p n 8 _),
      stackStore c .sd 9 13 0 (KA.sp - 0x31b0) (KA.nodeFind + 0x16a) 0xe50
        (atSlice r p n 0 _),
      stackStore c .sd 2 12 16 (KA.sp - 0x3330) (KA.nodeFind + 0x16c) 0xcd0
        (atStack r p n 16 _),
      stackStore c .sd 9 12 8 (KA.sp - 0x31a8) (KA.nodeFind + 0x16e) 0xe58
        (atSlice r p n 8 _),
      stackStore c .sd 2 14 32 (KA.sp - 0x3320) (KA.nodeFind + 0x170) 0xce0
        (atStack r p n 32 _)]
  rfl

/-- Both checks at the Rust API boundary and the actual descriptor
point to the first byte after the padded name. -/
theorem updated (st : Bytes) (p n : PAddr) :
    read (nextStack st p n) 0xe50 8 = p + 8 ∧
    read (nextStack st p n) 0xe58 8 = n - 8 ∧
    read (nextStack st p n) 0xcc8 8 = p + 8 ∧
    read (nextStack st p n) 0xcd0 8 = n - 8 := by
  simp (disch := decide +kernel) only [nextStack, read_write, read_other, and_self]

theorem parseRoot (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (p n : PAddr) (hn : 8 ≤ n.toNat) :
    ∃ r' st',
      program.run c.bank (KA.nodeFind + 0x116) (frame (nameRegs (saved r) p n) st m) 8 =
        some (KA.nodeFind + 0x174, frame (nextRegs r' p n) (nextStack st' p n) m) ∧
      Utf8 r' st' p n ∧ (Slash st → Slash st') ∧ r'.get 8 = r.get 8 := by
  obtain ⟨r', st', a, h, keep, out⟩ := utf8 c r st m p n
  have b := checkPad c m h hn
  have d := checkLimit c m h hn
  have e := advance c m h
  exact ⟨r', st', Program.chain (Program.chain (Program.chain a b) d) e, h, keep, out⟩

end M0.Runtime.Node
