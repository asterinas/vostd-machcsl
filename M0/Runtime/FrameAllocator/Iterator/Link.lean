import M0.Runtime.FrameAllocator.Iterator.Proof
import M0.Runtime.FrameAllocator.Low.Link

/-! Read the high cut and the empty final exclusion from the stack
left by the first split, independently of the actual cursor values. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation Pools
open M0.Regions.Normalize Iris
open Scan (Interval)

variable {n j : Nat} {p : Pair} {d : Interval} {s t : State} {rs : List Region}
    {a : Arena} {low high : PAddr}

theorem ready (input : Inputs rs a low high s.mem) (step : Low.Post n j p s t) :
    Ready n j p (upper a high) t := by
  have kept := (Edit.scratch step.scratch).inputs input
  exact ⟨step.toPositioned,⟨kept.cached.second,kept.cached.last,kept.empty⟩,kept.space⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready n j p d s) :
    (contract (GF := GF) cpu n j p d s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Iterator
