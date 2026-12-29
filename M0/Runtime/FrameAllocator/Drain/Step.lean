import M0.Runtime.FrameAllocator.Drain.Step.Effects

/-! Run the full inner split loop, release the allocator and resume
the two nested subtraction iterators for the next scheduled interval. -/
namespace M0.Runtime.FrameAllocator.Drain.Step
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open Chunk
open Schedule (Job)
open Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig} {img : Image} {s : State}
    {c : Cursors} {x : Job} {xs : List Job} {root : RegMap} {model : Model}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (ok : Buddy.ImageOK img) (ready : Ready b img c x root model s)
    (suffix : (x::xs) <:+ Advance.schedule b c) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (s.own cpu)
      rows (Advance.dest xs.head?)
      iprop(∃ t : State, ⌜Post b c x xs root model s t⌝ ∗ t.own cpu) := by
  obtain ⟨callback,z,call,held,request⟩ := ready.start
  obtain ⟨u,exec,loop⟩ := Sequence.path (rsw := rsw) cpu hc bank p cov ram ok call request
  have access := Tree.access cpu hc b rsw
  have unlock := ReturnAdd.valid cpu hc bank access loop.ready
  unfold Binary.Contract.Valid at unlock
  dsimp only [ReturnAdd.contract,Segment.contract] at unlock
  refine Binary.path.bind (post := fun v => ReturnAdd.Post callback u v (model.amount + bytes b c x))
    (own := fun v => v.own cpu) (exec.append unlock) ?_
  intro v release
  obtain ⟨t,path,it⟩ := Advance.path cpu hc bank access (restore held loop release) suffix
  apply path.consequence .rfl
  iintro Ht
  iexists t
  iframe Ht
  ipureintro
  exact ⟨callback,u,v,held,loop,release,it⟩

end M0.Runtime.FrameAllocator.Drain.Step
