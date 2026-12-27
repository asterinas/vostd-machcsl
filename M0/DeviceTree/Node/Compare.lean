import M0.DeviceTree.Node.Boot

/-! Compare the empty slice used by the root against the empty component
of the search key. The compiler calls memcmp with a zero length. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def matched (r : RegMap) (p n : PAddr) : RegMap :=
  let r := (nextRegs r p n).set 26 Find.keyVA
  (r.set 10 (p+4)).set 10 0

def matchedStack (st : Bytes) (p n : PAddr) :=
  write (write (nextStack st p n) 0xcd8 8 0) 0xce8 8 (p+4)

theorem emptyKey (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    {p n : PAddr} (h : Utf8 r st p n) :
    program.run c.bank afterRoot (frame (nextRegs r p n) (nextStack st p n) m) 1 =
      some (KA.nodeFind + 0x1c8,
        frame ((nextRegs r p n).set 26 Find.keyVA) (nextStack st p n) m) := by
  have a : effective (nextRegs r p n) 2 0x40 = KA.sp - 0x3300 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x40#12) = _
    decide +kernel
  have v : read (nextStack st p n) 0xd00 8 = Find.keyVA := h.key
  rw [one Blocks.b542]
  simp only [sites, Blocks.b542, basic, Option.getD_some]
  rw [stackLoad c .ld 26 2 0x40 (KA.sp - 0x3300) (KA.nodeFind + 0x176) 0xd00 a]
  simp only [Load.width, Load.extend, v]
  rfl

theorem mask_eq (x : PAddr) : applyWord (· &&& ·) (-1) x = x := by
  rw [applyWord_eq]
  exact BitVec.allOnes_and (x := x)

theorem testEmpty (c : Context) (r : RegMap) (st : Bytes) (p n : PAddr) (m : Memory) :
    program.run c.bank (KA.nodeFind + 0x1c8)
      (frame ((nextRegs r p n).set 26 Find.keyVA) (nextStack st p n) m) 1 =
      some (KA.nodeFind + 0x1d6, frame (matched r p n) (matchedStack st p n) m) := by
  have a : effective ((nextRegs r p n).set 26 Find.keyVA) 2 0x18 = KA.sp - 0x3328 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x18#12) = _
    decide +kernel
  have b : effective (((nextRegs r p n).set 26 Find.keyVA).set 10 (p+4)) 2 0x28 =
      KA.sp - 0x3318 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x28#12) = _
    decide +kernel
  have d : effective (((nextRegs r p n).set 26 Find.keyVA).set 10 (p+4)) 2 0x38 =
      KA.sp - 0x3308 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x38#12) = _
    decide +kernel
  have v : read (matchedStack st p n) 0xcf8 8 = 0 := by
    simp (disch := decide +kernel) only [matchedStack, nextStack, read_write, read_other]
  rw [one Blocks.b548]
  simp only [sites, Blocks.b548, basic, Option.getD_some]
  rw [stackStore c .sd 2 0 0x18 (KA.sp - 0x3328) (KA.nodeFind + 0x1ca) 0xcd8 a,
      core (KA.nodeFind + 0x1ce) 10 (applyWord (· &&& ·) (-1) (p+4)), mask_eq,
      stackStore c .sd 2 10 0x28 (KA.sp - 0x3318) (KA.nodeFind + 0x1d0) 0xce8 b]
  change Early.run _ (frame _ (matchedStack st p n) m) _ _ = _
  rw [stackLoad c .ld 10 2 0x38 (KA.sp - 0x3308) (KA.nodeFind + 0x1d2) 0xcf8 d]
  simp only [Load.width, Load.extend, v]
  rfl

def compared (r : RegMap) (p n : PAddr) :=
  let r := (((matched r p n).set 10 (p+4)).set 11 Find.keyVA).set 12 0
  let r := (r.set 1 (KA.nodeFind + 0x1dc + 0x5000)).set 1 (KA.nodeFind + 0x1e4)
  ((r.set 10 0).set 10 0).set 26 1

theorem compare (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    {p n : PAddr} (h : Utf8 r st p n) :
    program.run c.bank (KA.nodeFind + 0x1d6)
      (frame (matched r p n) (matchedStack st p n) m) 4 =
      some (KA.nodeFind + 0x1ea, frame (compared r p n) (matchedStack st p n) m) := by
  have a : effective (((matched r p n).set 10 (p+4)).set 11 Find.keyVA) 2 0x48 =
      KA.sp - 0x32f8 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x48#12) = _
    decide +kernel
  have v : read (matchedStack st p n) 0xd08 8 = 0 := h.empty
  have first :
      program.run c.bank (KA.nodeFind + 0x1d6)
        (frame (matched r p n) (matchedStack st p n) m) 1 =
      some (KA.memcmp,
        frame (((((matched r p n).set 10 (p+4)).set 11 Find.keyVA).set 12 0 |>.set 1
          (KA.nodeFind + 0x1dc + 0x5000)).set 1 (KA.nodeFind + 0x1e4)) (matchedStack st p n) m) := by
    rw [one Blocks.b549]
    simp only [sites, Blocks.b549, basic, Option.getD_some]
    rw [core (KA.nodeFind + 0x1d8) 10 (applyWord (· + ·) 0 (p+4)),
        show applyWord (· + ·) 0 (p+4) = p+4 by simp [applyWord_eq],
        core (KA.nodeFind + 0x1da) 11 Find.keyVA,
        stackLoad c .ld 12 2 0x48 (KA.sp - 0x32f8) (KA.nodeFind + 0x1dc) 0xd08 a]
    simp only [Load.width, Load.extend, v]
    rfl
  refine Program.chain (n := 3) first ?_
  kernel_rfl

theorem compareEmpty (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    {p n : PAddr} (h : Utf8 r st p n) :
    program.run c.bank afterRoot (frame (nextRegs r p n) (nextStack st p n) m) 6 =
      some (KA.nodeFind + 0x1ea, frame (compared r p n) (matchedStack st p n) m) :=
  Program.chain (Program.chain (emptyKey c m h) (testEmpty c r st p n m)) (compare c m h)

end M0.Runtime.Node
