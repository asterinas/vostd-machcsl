import M0.Runtime.Kspace.Table.Claim.Proof

/-! The release fence precedes publication of the shared reference.
The output may be anywhere below the descriptor array, with checked
writable slots for the discriminant and pointer. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u v : State} {a dst ra : PAddr} {b : BootConfig} {m n : Memory}

theorem post (p : Plan b) (h : Ready b s a dst) : Post b s (result b s a dst) a dst := by
  have edit := edits p h.frame s
  obtain ⟨writes,found⟩ := h.output.result edit.toShape a
  exact ⟨kept b s a,found,(cells p h).keep p h.frame writes h.low,_,
    edit.widen (Nat.le_refl _) (by omega),writes⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem run (h : Ready b s a dst) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b s t a dst :=
  ⟨_,path cpu hc bank p cov ram h,post p h⟩

theorem valid (h : Ready b s a dst) :
    (contract (GF := GF) cpu b s a dst).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (path (rsw := rsw) cpu hc bank p cov ram h).consequence .rfl
  iintro H
  iexists result b s a dst
  iframe H
  ipureintro
  exact post p h

end M0.Runtime.Kspace.Table.Claim
