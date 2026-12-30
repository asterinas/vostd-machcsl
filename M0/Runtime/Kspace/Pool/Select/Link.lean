import M0.Runtime.Kspace.Pool.Select.Proof

/-! The checked accept branch is the only additional window beyond
the local miss used for the initial refill. -/
namespace M0.Runtime.Kspace.Pool.Select
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open GlobalSearch (counts)
open Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {g l : Model} {req k : Nat}

theorem footprint : rows = Miss.Search.rows ++ extra := by kernel_rfl

theorem run (h : Ready b s g l req) :
    ∃ t, Route blocks.sites Miss.Search.entry s (exitPC l req) t ∧ Post b s t g l req := by
  have later : Search.Accept KA.localAllocChunk blocks req 18 (selected l req) := by
    intro _ _
    kernel_rfl
  obtain ⟨t,path,result⟩ := Search.run (Miss.Search.linked accept) later h.search (first l h.small)
  exact ⟨t,path,h.post result⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready b s g l req) :
    (contract (GF := GF) cpu b s g l req).Valid phys K cpu cfg :=
  Route.valid cpu hc image access (run h)

end M0.Runtime.Kspace.Pool.Select
