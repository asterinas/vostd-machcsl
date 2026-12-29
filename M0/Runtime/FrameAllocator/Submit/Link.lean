import M0.Runtime.FrameAllocator.Submit.Proof

/-! The path uses the same address-translation access as its caller.
The first free interval requires no additional capacity hypothesis. -/
namespace M0.Runtime.FrameAllocator.Submit
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation Pools Iris

variable {b : BootConfig} {c : Cursors} {s t : State} {img : Image} {r : FreeRAM}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (supply : Captured.Supply b c r)
    (start : Begin.Post b c s t) (globals : Feed.Globals img t.mem) :
    ∃ q, Binary.path phys K cpu cfg entry (t.own cpu) rows exitPC (q.own cpu) ∧
      Post b c img t q := by
  obtain ⟨q,exec,post⟩ := run p supply start globals
  exact ⟨q,exec.path cpu hc bank access,post⟩

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (supply : Captured.Supply b c r)
    (start : Begin.Post b c s t) (globals : Feed.Globals img t.mem) :
    (contract (GF := GF) cpu b c img t).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run p supply start globals)

end M0.Runtime.FrameAllocator.Submit
