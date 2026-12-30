import M0.Runtime.Kspace.Table.AllocEntry.Failure.Proof
import M0.Runtime.Kspace.Table.AllocEntry.Link

/-! Carry any failure certificate for the one-page call to the panic
entry. The callback supplies its own code window and state relation. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Failure
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {rsw : Nat → BitVec 2} {b : BootConfig}
    {s : State} {root value : PAddr} {d idx : Nat} {l : BitVec 8} {img : Image}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)

include hc image

theorem run (access : Mapped.Access cpu cfg K) (miss : s.regs.get 10 ≠ 1) :
    ∃ t, Binary.path phys K cpu cfg allocReturn (s.own cpu) rows KA.allocFailure (t.own cpu) ∧
      Post s t :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute miss),post s⟩

theorem valid (access : Mapped.Access cpu cfg K) (miss : s.regs.get 10 ≠ 1) :
    (contract (GF := GF) cpu s).Valid phys K cpu cfg := by
  exact Segment.valid cpu hc image access ⟨_,execute miss,post s⟩

theorem runCaller (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s root d idx value l) (a : Allocate img s value l)
    (body : Binary.Code) (trace : State → State → Prop)
    (failure : ∀ u, Called s u d l → ∃ v,
      Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
        (u.own cpu) body allocReturn (v.own cpu) ∧ trace u v ∧ v.regs.get 10 ≠ 1) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) (startRows ++ body ++ rows) KA.allocFailure (t.own cpu) ∧
      ∃ u v, Called s u d l ∧ trace u v ∧ v.regs.get 10 ≠ 1 ∧ Post v t := by
  obtain ⟨u,head,called⟩ := AllocEntry.run (rsw := rsw) cpu hc image p cov ram h a
  obtain ⟨v,request,report,miss⟩ := failure u called
  obtain ⟨t,panic,done⟩ := run cpu hc image (Tree.access cpu hc b rsw) miss
  exact ⟨_,(head.append request).append panic,u,v,called,report,miss,done⟩

end M0.Runtime.Kspace.Table.AllocEntry.Failure
