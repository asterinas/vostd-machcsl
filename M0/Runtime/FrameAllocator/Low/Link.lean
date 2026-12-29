import M0.Runtime.FrameAllocator.Low.Proof
import M0.Runtime.FrameAllocator.Find.Link

/-! The row selected by the forward scan supplies the two actual
region loads, and the first two cached words supply the exclusion. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation Pools
open M0.Regions.Normalize Iris
open Scan (Interval)

variable {n j i : Nat} {s t : State} {x : Region} {d : Interval}
    {rs : List Region} {a : Arena} {low high : PAddr}

theorem ready (input : Inputs rs a low high s.mem) (step : Find.Post rs j s t)
    (found : Find.findFrom rs j = some i) (lt : i < rs.length) :
    Ready rs.length i rs[i] (lower a low) t := by
  rw [← step.mem] at input
  exact ⟨⟨step.regs,step.found i found⟩,
    Mark.Select.record (Nat.lt_of_lt_of_le lt input.table.fits) (input.table.entries.2 ⟨i,lt⟩),
    input.cached.first,input.cached.cursor,input.space⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready n j x d s) :
    (contract (GF := GF) cpu n j x d s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Low
