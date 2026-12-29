import M0.DeviceTree.Node.Compare

/-! Build the Rust split iterator with the unit-address delimiter '@'.
The slice fed to it is the empty name read from the FDT root. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def delimiter : PAddr := 0x4000000040

private def out1 (r : RegMap) (p n : PAddr) := (compared r p n).set 10 1
private def out2 (r : RegMap) (p n : PAddr) := (out1 r p n).set 12 0
private def out3 (r : RegMap) (p n : PAddr) := (out2 r p n).set 11 (p + 4)
private def out4 (r : RegMap) (p n : PAddr) :=
  ((out3 r p n).set 11 0x4000000000).set 11 delimiter

def splitRegs (r : RegMap) (p n : PAddr) :=
  let r := (out4 r p n).set 10 (KA.sp - 0x32a0)
  (r.set 1 ((rv_pc% KA.nodeFind [189]) - 0x1000)).set 1 (rv_pc% KA.nodeFind [191])

def splitFrame (st : Bytes) (p n : PAddr) :=
  let st := write (matchedStack st p n) 0xd60 8 0
  let st := write (write st 0xd68 8 0) 0xd70 8 (p+4)
  let st := write (write st 0xd78 8 0) 0xd80 8 0
  let st := write (write st 0xd88 8 0) 0xd90 8 delimiter
  write (write st 0xd98 1 1) 0xda0 2 1

theorem buildIterator (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) :
    program.run c.bank (rv_pc% KA.nodeFind [174]) (frame (compared r p n) (matchedStack st p n) m) 1 =
      some (KA.splitNext, frame (splitRegs r p n) (splitFrame st p n) m) := by
  have e0 : effective (out1 r p n) 2 0xa0 = KA.sp - 0x32a0 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xa0#12) = _
    decide +kernel
  have e1 : effective (out1 r p n) 2 0x38 = KA.sp - 0x3308 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x38#12) = _
    decide +kernel
  have e2 : effective (out2 r p n) 2 0xa8 = KA.sp - 0x3298 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xa8#12) = _
    decide +kernel
  have e3 : effective (out2 r p n) 2 0x28 = KA.sp - 0x3318 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x28#12) = _
    decide +kernel
  have e4 : effective (out3 r p n) 2 0xb0 = KA.sp - 0x3290 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xb0#12) = _
    decide +kernel
  have e5 : effective (out3 r p n) 2 0xb8 = KA.sp - 0x3288 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xb8#12) = _
    decide +kernel
  have e6 : effective (out4 r p n) 2 0xc0 = KA.sp - 0x3280 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xc0#12) = _
    decide +kernel
  have e7 : effective (out4 r p n) 2 0xc8 = KA.sp - 0x3278 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xc8#12) = _
    decide +kernel
  have e8 : effective (out4 r p n) 2 0xd0 = KA.sp - 0x3270 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xd0#12) = _
    decide +kernel
  have e9 : effective (out4 r p n) 2 0xd8 = KA.sp - 0x3268 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xd8#12) = _
    decide +kernel
  have e10 : effective (out4 r p n) 2 0xe0 = KA.sp - 0x3260 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0xe0#12) = _
    decide +kernel
  have sz : read (write (matchedStack st p n) 0xd60 8 0) 0xcf8 8 = 0 := by
    simp (disch := decide +kernel) only [matchedStack, nextStack, read_write, read_other]
  have ptr : read (write (write (matchedStack st p n) 0xd60 8 0) 0xd68 8 0) 0xce8 8 = p + 4 := by
    simp (disch := decide +kernel) only [matchedStack, read_write, read_other]
  rw [one Blocks.nodeFind_at174]
  simp only [sites, Blocks.nodeFind_at174, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [175]) 10 1]
  change Early.run _ (frame (out1 r p n) _ m) _ _ = _
  rw [stackStore c .sd 2 0 0xa0 (KA.sp - 0x32a0) (rv_pc% KA.nodeFind [176]) 0xd60 e0]
  rw [stackLoad c .ld 12 2 0x38 (KA.sp - 0x3308) (rv_pc% KA.nodeFind [177]) 0xcf8 e1]
  change Early.run _ (frame ((out1 r p n).set 12 (read _ 0xcf8 8)) _ m) _ _ = _
  erw [sz]
  change Early.run _ (frame (out2 r p n) _ m) _ _ = _
  rw [stackStore c .sd 2 12 0xa8 (KA.sp - 0x3298) (rv_pc% KA.nodeFind [178]) 0xd68 e2]
  rw [stackLoad c .ld 11 2 0x28 (KA.sp - 0x3318) (rv_pc% KA.nodeFind [179]) 0xce8 e3]
  change Early.run _ (frame ((out2 r p n).set 11 (read _ 0xce8 8)) _ m) _ _ = _
  erw [ptr]
  change Early.run _ (frame (out3 r p n) _ m) _ _ = _
  rw [stackStore c .sd 2 11 0xb0 (KA.sp - 0x3290) (rv_pc% KA.nodeFind [180]) 0xd70 e4]
  rw [stackStore c .sd 2 12 0xb8 (KA.sp - 0x3288) (rv_pc% KA.nodeFind [181]) 0xd78 e5]
  rw [core (rv_pc% KA.nodeFind [182]) 11 0x4000000000, core (rv_pc% KA.nodeFind [183]) 11 delimiter]
  change Early.run _ (frame (out4 r p n) _ m) _ _ = _
  rw [stackStore c .sd 2 0 0xc0 (KA.sp - 0x3280) (rv_pc% KA.nodeFind [184]) 0xd80 e6]
  rw [stackStore c .sd 2 12 0xc8 (KA.sp - 0x3278) (rv_pc% KA.nodeFind [185]) 0xd88 e7]
  rw [stackStore c .sd 2 11 0xd0 (KA.sp - 0x3270) (rv_pc% KA.nodeFind [186]) 0xd90 e8]
  rw [stackStore c .sb 2 10 0xd8 (KA.sp - 0x3268) (rv_pc% KA.nodeFind [187]) 0xd98 e9]
  rw [stackStore c .sh 2 10 0xe0 (KA.sp - 0x3260) (rv_pc% KA.nodeFind [188]) 0xda0 e10]
  have top : applyWord (· + ·) (KA.sp - 0x3340) 0xa0 = KA.sp - 0x32a0 := by decide +kernel
  rw [core (rv_pc% KA.nodeFind [189]) 10 (applyWord (· + ·) (KA.sp - 0x3340) 0xa0), top]
  rfl

end M0.Runtime.Node
