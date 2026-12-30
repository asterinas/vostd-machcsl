import M0.Runtime.Kspace.Pool.Finish.Stack

/-! The free-head vtable's on_drop method receives exactly the direct
mapping of the first page. It returns immediately. The subsequent
destructor check skips the optional second call. -/
namespace M0.Runtime.Kspace.Pool.Finish.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read move branch core)

set_option maxRecDepth 65536
set_option maxHeartbeats 1650000

variable {b : BootConfig} {s : State} {a sp ret : PAddr}

def offset (a : PAddr) := (Unused.cursor a >>> 6) <<< 12
def bias : PAddr := (15 : PAddr) <<< 47
def highBias : PAddr := ((15 : PAddr) <<< 35) + 1

theorem physicalAddress (aligned : a.toNat % 4096 = 0) :
    offset a + ((1 : PAddr) <<< 51) = a := by
  have e := congrArg (· ^^^ Buddy.size 0) (Buddy.fromCursor aligned 0)
  simp only [Buddy.buddyAddr,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at e
  exact e

theorem lo (aligned : a.toNat % 4096 = 0) : bias + offset a = a + Setup.direct := by
  have e := congrArg (· + Setup.direct) (physicalAddress aligned)
  rw [BitVec.add_assoc,show ((1 : PAddr) <<< 51) + Setup.direct = bias by decide] at e
  exact (BitVec.add_comm _ _).trans e

theorem hi (aligned : a.toNat % 4096 = 0) :
    offset a + (highBias <<< 12) = a + Setup.direct + 4096 := by
  rw [show highBias <<< 12 = bias + 4096 by decide,← BitVec.add_assoc,BitVec.add_comm _ bias,lo aligned]

def computed (s : State) (a sp : PAddr) : State :=
  let u := ((loaded s a sp).set 11 (Unused.cursor a >>> 6)).set 11 (offset a)
  (u.set 12 ((15 : PAddr) <<< 35)).set 12 highBias

def dispatched (s : State) (a sp : PAddr) := (computed s a sp).set 13 KA.onDrop

def sent (s : State) (a sp : PAddr) : State :=
  let r := ((dispatched s a sp).regs.set 10 bias).set 12 (highBias <<< 12)
  let r := (r.set 10 (a + Setup.direct)).set 11 (a + Setup.direct + 4096)
  ⟨(r.set 11 (frame sp + 8)).set 10 (Unused.cursor a),
    install (pushed s a sp).mem (payload a sp)⟩

def released (s : State) (a sp : PAddr) := (((sent s a sp).set 1 resumePC).set 11 0).set 10 (-1)

theorem computeRun (s : State) (a sp : PAddr) :
    Early.run offsetPC (loaded s a sp) compute imageBank = some (dispatchPC,computed s a sp) := by
  apply Instruction.link (ops := rv_ops% compute) (by kernel_rfl)
  unfold loaded State.set
  erw [Segment.shr (Unused.cursor a >>> 6),Segment.shl (offset a),
    Segment.shl ((15 : PAddr) <<< 35),Steps.addi highBias]
  rfl

theorem dispatchRun (h : Ready b s a sp ret) :
    Early.run dispatchPC (computed s a sp) dispatch imageBank = some (rangePC,dispatched s a sp) := by
  have funptr : Read imageBank (pushed s a sp).mem (Enlist.table + 32) 8 KA.onDrop :=
    ⟨by decide +kernel,(afterStack h.layout h.dispatch (spillsEdit h.layout s a)).callback⟩
  apply Instruction.link (ops := rv_ops% dispatch) (by kernel_rfl)
  unfold computed State.set
  erw [PadIntegral.load (op := .ld) funptr]
  rfl

theorem rangeRun (h : Ready b s a sp ret) :
    Early.run rangePC (dispatched s a sp) range imageBank = some (invokePC,sent s a sp) := by
  have cells : CanStore (pushed s a sp).mem
      [(frame sp + 8,a + Setup.direct),(frame sp + 16,a + Setup.direct + 4096)] := h.args
  apply Instruction.link (ops := rv_ops% range) (by kernel_rfl)
  unfold dispatched State.set
  erw [Segment.shl bias,Segment.shl (highBias <<< 12),Segment.add (a + Setup.direct)
      (by exact lo h.frame.aligned),
    Segment.add (a + Setup.direct + 4096) (by exact hi h.frame.aligned),
    Segment.save cells,Segment.save cells.tail,Steps.addi (frame sp + 8),move (Unused.cursor a)]
  rfl

theorem invokeRun (s : State) (a sp : PAddr) :
    Early.run invokePC (sent s a sp) invoke imageBank = some (resumePC,(sent s a sp).set 1 resumePC) :=
  by kernel_rfl

theorem sentMem (s : State) (a sp : PAddr) :
    (sent s a sp).mem = install s.mem (writes s.regs a sp) := by
  rw [writes,install_append]; rfl

theorem resumeRun (h : Ready b s a sp ret) :
    Early.run resumePC ((sent s a sp).set 1 resumePC) resume imageBank =
      some (writePC,released s a sp) := by
  have missing : Read imageBank (sent s a sp).mem (Enlist.table + 0) 8 0 := by
    rw [sentMem,show (0 : PAddr) = 0#64 by rfl,BitVec.add_zero]
    exact ⟨by decide +kernel,(afterStack h.layout h.dispatch (footprint h.layout s a)).destructor⟩
  apply Instruction.link (ops := rv_ops% resume) (by kernel_rfl)
  unfold State.set
  erw [PadIntegral.load (op := .ld) missing,
    branch (dest := releasePC) true (by decide +kernel) (by rfl) (by kernel_rfl),core 10 (-1)]
  rfl

theorem callbackRun (h : Ready b s a sp ret) :
    Early.run offsetPC (loaded s a sp) callback imageBank = some (writePC,released s a sp) :=
  Early.run_chain (Early.run_chain (Early.run_chain (Early.run_chain
    (computeRun s a sp) (dispatchRun h)) (rangeRun h)) (invokeRun s a sp)) (resumeRun h)

end M0.Runtime.Kspace.Pool.Finish.Drop
