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

variable {d : LogSite} {base limit : PAddr}

abbrev First (d : LogSite) (base : PAddr) (r : RegMap) (w v : PAddr) (xs : Bytes)
    (q : RegMap) (ds : List LowerHex.Byte) :=
  LowerHex.Output hexLayout (startAt d).buffer
    (startDigits d base (childRegs r w xs d) v) base q ds

theorem startReady (d : LogSite) (base : PAddr) (r : RegMap) (v : PAddr) (st : Bytes) :
    (startAt d).Ready (startDigits d base r v) (rangeStack st d) :=
  ⟨rfl,rfl,(savedRange st d).toLiveFields⟩

theorem startCaller (out : First d base r w v xs q ds) (a : PAddr) :
    RangeCaller ((startAt d).returned q ds a) d := by
  have regs := Endpoint.regs (e := startAt d) out a
  exact ⟨regs.ok,regs.sp.trans (by cases d <;> kernel_rfl),regs.s0,regs.s1⟩

theorem startSaved (out : First d base r w v xs q ds) (st : Bytes) :
    RangeSaved ((startAt d).output q (rangeStack st d) ds) d := by
  apply (savedRange st d).keep
  intro j hj
  apply Endpoint.keep (startValidAt d) _ _ out.bounds
  have ample : 0x108 ≤ d.top := by cases d <;> decide +kernel
  change d.top - 0x108 + 8 ≤ j
  omega

theorem startAbove (out : First d base r w v xs q ds) (j : Nat) (hj : d.top ≤ j) :
    (startAt d).output q (rangeStack (childBytes r w xs d) d) ds j = xs j := by
  have ample : 0x108 ≤ d.top := by cases d <;> decide +kernel
  rw [Endpoint.keep (startValidAt d) _ _ out.bounds _ (by change d.top - 0x108 + 8 ≤ _; omega),
      rangeAbove d _ _ (by omega),child_above d _ _ _ _ hj]

theorem completed (out : First d base r w v xs q ds) (a z y : PAddr)
    (last : LowerHex.Output hexLayout (endAt d).buffer
      (lastDigits d limit (afterDots ((startAt d).returned q ds a) z)) limit t hi) :
    RangeResultAt d base limit r (childBytes r w xs d) ((endAt d).returned t hi y)
      ((endAt d).output t ((startAt d).output q (rangeStack (childBytes r w xs d) d) ds) hi) := by
  have u := Endpoint.regs (e := startAt d) out a
  have f := Endpoint.regs (e := endAt d) last y
  refine ⟨f.ok,f.sp.trans (by cases d <;> kernel_rfl),f.s3.trans u.s3,f.s7.trans u.s7,
    f.gp.trans u.gp,f.s10.trans u.s10,f.s11.trans u.s11,?_,ds,hi,q,t,out.digits,last.digits,rfl⟩
  intro j hj
  have ample : 0x108 ≤ d.top := by cases d <;> decide +kernel
  rw [Endpoint.keep (endValidAt d) _ _ last.bounds _ (by change d.top - 0xe8 + 8 ≤ _; omega),
      Endpoint.keep (startValidAt d) _ _ out.bounds _ (by change d.top - 0x108 + 8 ≤ _; omega),
      rangeAbove d _ _ hj]

end M0.Runtime.Format.Console
