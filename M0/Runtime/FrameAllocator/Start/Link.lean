import M0.Runtime.FrameAllocator.Start.Proof
import M0.Runtime.FrameAllocator.Take.Link

/-! The region publication and the two allocator ranges come from
the preceding calls. Neither is inferred from a test configuration. -/
namespace M0.Runtime.FrameAllocator.Start
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Iris

variable {rs : List Region} {s t u : State} {a : Arena} {low high : PAddr}

theorem ready (old : Mark.Table rs s.mem) (taken : Take.Post s t a low high) : Ready rs t :=
  ⟨taken.sp,taken.table old,taken.space⟩

theorem Post.inputs (h : Post rs s t) (start : Ready rs s) (cached : Take.Cached s.mem a low high) :
    Inputs rs a low high t.mem :=
  ⟨start.table.keep h.writes,fun slot => h.writes.has (start.space slot),
    cached.keep h.writes,h.empty⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready rs s) :
    (contract (GF := GF) cpu s rs).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Start
