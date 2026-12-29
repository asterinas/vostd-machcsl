import M0.Runtime.Metadata.Scan.Proof
import M0.Runtime.Metadata.Scan.Geometry
import M0.Runtime.Metadata.Snapshot.Link

/-! Instantiate the first search from the newly published interval and
the exact state of the allocator, keeping all descriptor slots fresh. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {b : BootConfig} {c : Pools.Cursors} {m : Model} {i : Item}
    {s t u v : State} {a : PAddr}

theorem ready (p : Plan b) (track : Track.Post u v (Track.region b))
    (snapshot : Snapshot.Post v s b c.low.tail c.high.tail) :
    Ready (model b c) s :=
  ⟨⟨ordered p,snapshot.bounds track,snapshot.saved,snapshot.published track,snapshot.space⟩,
    snapshot.sp,snapshot.start,snapshot.fresh⟩

theorem Progress.cell (step : Progress s t) (p : Plan b) (h : Slot.Frame b a)
    (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a :=
  old.keep step.edit (h.below p)

theorem Post.fresh (post : Post m s t) (p : Plan b) (old : Slot.Fresh b s.mem) :
    Slot.Fresh b t.mem :=
  fun a h => post.toProgress.cell p h (old a h)

theorem Post.called (post : Post m s t) (hit : m.first = some i) : Called m i t := by
  have h := post.outcome
  rw [hit] at h
  exact h

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready m s) :
    (contract (GF := GF) cpu m s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Scan
