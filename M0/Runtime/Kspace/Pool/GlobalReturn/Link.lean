import M0.Runtime.Kspace.Pool.GlobalReturn.Proof
import M0.Runtime.Kspace.Pool.Search.Spec

/-! The failed search preserves the whole frame. A successful pop can
reuse this return when it has re-established the same saved words. -/
namespace M0.Runtime.Kspace.Pool.GlobalReturn
open MachCSL M0.Early M0.Mapped Metadata Allocation Iris

variable {s t u v : State} {base sp : PAddr} {r : RegMap}

theorem ready (guard : GlobalCall.Guard s u base sp)
    (frame : Miss.Frame.Post u v (sp + Miss.frameShift))
    (search : Search.Preserved v t) : Ready t u.regs := by
  refine ⟨(search.keeps _ (by decide)).trans ?_,?_,guard.ra⟩
  · rw [guard.stack]; exact frame.sp
  · rw [guard.stack,search.mem]; exact frame.saved

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (success : Bool) (h : Ready s r) :
    (contract (GF := GF) cpu success s r).Valid phys K cpu cfg :=
  Borrow.Segment.valid cpu hc bank access (run success h)

end M0.Runtime.Kspace.Pool.GlobalReturn
