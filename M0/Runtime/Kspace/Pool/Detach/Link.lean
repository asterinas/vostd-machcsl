import M0.Runtime.Kspace.Pool.Detach.Proof
import M0.Runtime.Kspace.Pool.Detach.Path

/-! Use the same translation resource for all descriptor accesses
and the mapped ELF data. The caller retains that resource at either
the exact-order success epilogue or the beginning of the split path. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable (src : Target) {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)

include hc bank

theorem endPath (access : Mapped.Access cpu cfg K)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va a 7) (Slot.pa b a 7))
    (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Binary.path phys K cpu cfg src.countPC ((cleared base b s k a xs).own cpu)
      src.endRows (src.exitPC req k) ((result base b s k a xs).own cpu) := by
  have size := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (countRun src h (lengthAt l h))
  have slot : Has (shorten base b k a xs s.mem) (Slot.pa b a 7) 8 :=
    ((unlinkShape l _).has ⟨_,h.bucket.chain.1.tag⟩).put _ _ _
  have tag := Fill.store cpu hc access (s := counted base b s k a xs)
    dyn src.tagPC src.tagRow 20 0 56 0 rfl rfl slot
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (testRun src h)
  cases src <;> exact (size.append tag).append finish

variable (p : Plan b) (cov : Descriptor.covered b)
include p cov

theorem runAt (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → ∀ j, j < 8 →
      Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))
    (h : Ready b s req k a xs id base cap) :
    ∃ t, Binary.path phys K cpu cfg src.entry (s.own cpu) src.rows (src.exitPC req k) (t.own cpu) ∧
      Post b s t req k a xs id base := by
  have read := headPath src cpu hc bank access dyn p cov h
  have edit := backPath src cpu hc bank access dyn h
  have drop := clearPath src cpu hc access dyn h
  have finish := endPath src cpu hc bank access (dyn h.bucket.chain.1.frame 7 (by decide)) (bounds p h) h
  exact ⟨_,((read.append edit).append drop).append finish,postOf p h⟩

variable {rsw : Nat → BitVec 2} (ram : b.ram.Within machine.ram)
include ram

theorem run (h : Ready b s req k a xs id base cap) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg src.entry (s.own cpu)
      src.rows (src.exitPC req k) (t.own cpu) ∧ Post b s t req k a xs id base :=
  runAt src cpu hc bank p cov (Tree.access cpu hc b rsw) (Slot.dynamic cpu hc p cov ram) h

theorem valid (h : Ready b s req k a xs id base cap) :
    (src.contract (GF := GF) cpu b s req k a xs id base).Valid phys
      (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) src cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [Target.contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Detach
