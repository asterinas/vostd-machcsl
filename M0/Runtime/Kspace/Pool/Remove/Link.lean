import M0.Runtime.Kspace.Pool.Remove.Preserve
import M0.Runtime.Kspace.Pool.Remove.Count
import M0.Runtime.Kspace.Pool.Detach.Link

/-! Use the same translation resource for all descriptor accesses
and the mapped ELF data. The caller retains that resource at either
the exact-order success epilogue or the beginning of the split path. -/
namespace M0.Runtime.Kspace.Pool.Remove
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s : State} {req k : Nat} {a id : PAddr} {xs : List PAddr}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)

include hc bank

variable (p : Plan b) (cov : Descriptor.covered b)
include p cov

theorem runAt (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → ∀ j, j < 8 →
      Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))
    (h : Ready b s req k a xs id) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC req k) (t.own cpu) ∧
      Post b s t req k a xs id := by
  obtain ⟨t,path,post⟩ := Detach.runAt .shared cpu hc bank p cov access dyn h.generic
  exact ⟨t,path,Post.ofGeneric post⟩

variable {rsw : Nat → BitVec 2} (ram : b.ram.Within machine.ram)
include ram

theorem run (h : Ready b s req k a xs id) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows (exitPC req k) (t.own cpu) ∧ Post b s t req k a xs id :=
  runAt cpu hc bank p cov (Tree.access cpu hc b rsw) (Slot.dynamic cpu hc p cov ram) h

theorem valid (h : Ready b s req k a xs id) :
    (contract (GF := GF) cpu b s req k a xs id).Valid phys
      (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Remove
