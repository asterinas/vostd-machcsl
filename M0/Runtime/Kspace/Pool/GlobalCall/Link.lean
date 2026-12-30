import M0.Runtime.Kspace.Pool.GlobalCall.Proof
import M0.Runtime.Kspace.Pool.Acquire.Spec

/-! Recover the guard slots and the call arguments from the lock result. -/
namespace M0.Runtime.Kspace.Pool.GlobalCall
open MachCSL M0.Early M0.Mapped FrameAllocator Allocation Iris

variable {s t : State} {base sp : PAddr}

theorem ready (lock : Acquire.Post s t base) (global : s.regs.get 22 = base)
    (stack : s.regs.get 2 = Pool.stack) (space : Framed s.mem) : Ready t base Pool.stack :=
  let now := space.keep lock.writes.toShape
  ⟨lock.disabled,lock.lock,(lock.keeps _ (by decide)).trans global,
    (lock.keeps _ (by decide)).trans stack,by decide +kernel,by decide +kernel,
    now.has (by decide +kernel),now.has (by decide +kernel),by decide +kernel⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s base sp) (nz : s.regs.get 9 ≠ 0)
    (space : Framed s.mem)
    (layout : Metadata.Callee.Frame.Layout Miss.Frame.frameSize (sp + Miss.frameShift)) :
    (contract (GF := GF) cpu s base sp).Valid phys K cpu cfg :=
  Metadata.Borrow.Segment.valid cpu hc bank access (run h nz space layout)

end M0.Runtime.Kspace.Pool.GlobalCall
