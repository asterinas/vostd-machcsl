import M0.Runtime.Format.RangeOutput
import M0.Runtime.Format.RangePoint

/-! The first call leaves the caller's saved words and formatter
available to the second call. The resulting stack includes exactly the
two frame writes and the two reversed digit stores. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped FrameMeta

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

variable {b : BootConfig} {r q t : RegMap} {w v : PAddr}
    {xs : Bytes} {ds hi : List LowerHex.Byte}

abbrev First (b : BootConfig) (r : RegMap) (w v : PAddr) (xs : Bytes)
    (q : RegMap) (ds : List LowerHex.Byte) :=
  LowerHex.Output hexLayout hexBuffer (digitsRegs b (childRegs r w xs) v) (trackedStart b) q ds

theorem startReady (b : BootConfig) (r : RegMap) (v : PAddr) (st : Bytes) :
    startFrame.Ready (digitsRegs b r v) (rangeStack st) := ⟨rfl,rfl,(savedRange st).toLiveFields⟩

theorem startCaller (out : First b r w v xs q ds) (a : PAddr) :
    RangeCaller (startFrame.returned q ds a) := by
  have regs := Endpoint.regs (e := startFrame) out a
  exact ⟨regs.ok,regs.sp.trans (by kernel_rfl),regs.s0,regs.s1⟩

theorem startSaved (out : First b r w v xs q ds) (st : Bytes) :
    RangeSaved (startFrame.output q (rangeStack st) ds) :=
  (savedRange st).keep (Endpoint.keep startValid _ _ out.bounds)

theorem startAbove (out : First b r w v xs q ds) (j : Nat) (hj : 0x3d80 ≤ j) :
    startFrame.output q (rangeStack (childBytes r w xs)) ds j = xs j := by
  rw [Endpoint.keep startValid _ _ out.bounds _ (by change 0x3c80 ≤ _; omega),
      rangeAbove _ _ (by omega),child_above _ _ _ _ hj]

theorem completed (out : First b r w v xs q ds) (a z y : PAddr)
    (last : LowerHex.Output hexLayout endFrame.buffer
      (endDigits b (afterDots (startFrame.returned q ds a) z)) b.limit t hi) :
    RangeResult b r (childBytes r w xs) (endFrame.returned t hi y)
      (endFrame.output t (startFrame.output q (rangeStack (childBytes r w xs)) ds) hi) := by
  have u := Endpoint.regs (e := startFrame) out a
  have f := Endpoint.regs (e := endFrame) last y
  refine ⟨f.ok,f.sp.trans (by kernel_rfl),f.s3.trans u.s3,f.s7.trans u.s7,f.gp.trans u.gp,?_,
    ds,hi,q,t,out.digits,last.digits,rfl⟩
  intro j hj
  rw [Endpoint.keep endValid _ _ last.bounds _ (by change 0x3ca0 ≤ _; omega),
      Endpoint.keep startValid _ _ out.bounds _ (by change 0x3c80 ≤ _; omega),
      rangeAbove _ _ hj]

end M0.Runtime.Format.Console
