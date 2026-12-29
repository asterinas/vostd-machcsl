import M0.Runtime.FrameAllocator.Begin.Spec
import M0.Runtime.FrameAllocator.Start.Link

/-! Only the save area, allocator header and three interval slots
change. All are below the first possible descriptor. -/
namespace M0.Runtime.FrameAllocator.Begin
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris M0.Regions.Normalize

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {s t u : State}

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (h : Ready b c s) :
    ∃ t : State, Binary.path phys K cpu cfg Take.entry (s.own cpu) rows
      Start.loopPC (t.own cpu) ∧ Post b c s t := by
  obtain ⟨u,take,post⟩ := Take.path cpu hc bank access h.take
  have start := Start.ready h.table post
  obtain ⟨t,exec,out⟩ := Start.run start
  have route := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  refine ⟨t,take.append route,?_,u,post,start,out⟩
  obtain ⟨_,_,save,locked,cached⟩ := post.trace
  exact (((h.frames.keep p save).keep p locked).keep p cached).keep p out.writes

end M0.Runtime.FrameAllocator.Begin
