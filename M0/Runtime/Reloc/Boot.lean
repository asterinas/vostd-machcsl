import M0.Runtime.Reloc.Enter
import M0.Runtime.Reloc.Reach

/-! A boot proof with the last concrete prefix at Fdt::cpus. The FDT
search and child iterator use per-call, address-independent certificates.
The property readers, count update, allocator, AP copies and metadata
path compose without an execution oracle for the suffix. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris M0.Early M0.Runtime.Reloc

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reloc.Child

structure Route where
  lookupBlocks : Nat
  children : Schedule

def Route.valid (route : Route) (img : Image) (dt : File) (expected : Nat) :=
  Enter.check img dt route.children.parent route.children.start route.lookupBlocks &&
    route.children.valid img dt expected

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {r : RegMap} {st : Bytes}

theorem Route.run (route : Route) (p : Allocation.Plan i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (pub : Node.PublishedFrom pa dt m img)
    (entry : Allocation.Processors.AtCpus i.config (Stack.frame r st (Node.blob pa dt :: m)))
    (h : route.valid img dt i.config.harts = true) :
    ∃ k t, program.run i.config.ram KA.cpus (Stack.frame r st (Node.blob pa dt :: m)) k =
      some (Allocation.invoke,t) ∧ Metadata.Arguments i.config t := by
  simp only [Route.valid,Schedule.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨lookup,hn,steps⟩ := h
  have f := files i ok mapped hn pub
  obtain ⟨_,_,left,atChild⟩ := f.enterCpus p entry (pub.globals i ok st) lookup
  obtain ⟨_,t,right,args⟩ := enumerate f p atChild steps
  exact ⟨_,t,Allocation.transfer left right,args⟩

end Reloc.Child

namespace Input
open Metadata

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}
    {route : Child.Route} {n budget : Nat}

/-- No suffix state, count register or report enters this check. -/
def untilCpus (img : Image) (budget : Nat) :=
  Snapshot.search pa dt img i.config (i.commonStart img) budget

theorem callFromCpus (h : Geometry.Suitable i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (entry : Snapshot.Reached pa dt img i.config (i.commonStart img) n)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ steps, AtCall i.config (i.commonStart img) (n+steps) := by
  obtain ⟨_,_,_,_,pref,pub,cpus,rel⟩ := entry
  obtain ⟨steps,_,exec,args⟩ := route.run (i.plan h) ok mapped pub cpus valid
  obtain ⟨t,real,related⟩ := View.simulation.run rel exec
  exact ⟨steps,t,Replay.Program.chain pref real,args.simulate View.simulation related⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootFromCpus (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Geometry.Suitable i.config)
    (pref : i.untilCpus img budget = some n)
    (valid : route.valid img dt i.config.harts = true) :
    ∃ steps, i.bootTo k a img (i.formatPoint (GF := GF) k img (n+steps+suffixBlocks i.config)) ∧
      (∃ count, i.Result k img (n+steps+suffixBlocks i.config) count) ∧ i.CopiesFrom k img (n+steps) := by
  have entry := Snapshot.search_sound (i.spaceCommon img (i.plan h).capacity) pref
  obtain ⟨steps,call⟩ := i.callFromCpus h (i.geometryFits h linked.tailLayout fits) args.mapped
    entry valid
  exact ⟨steps,i.bootFromCall k a args linked fits h call⟩

end Input
end M0.Runtime
