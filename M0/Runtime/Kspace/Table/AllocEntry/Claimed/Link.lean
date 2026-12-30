import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Proof

/-! Compose the checked call with MetaSlot::get_from_unused. The
claim returns to the allocation site's own continuation and leaves
the newly acquired child ready for the separate page-zeroing step. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Claimed
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t : State} {d : Nat} {a : PAddr} {l : BitVec 8}

theorem Post.shape (out : Post b s t a d l) : Shape s.mem t.mem := by
  obtain ⟨_,first,last⟩ := out.writes
  exact first.toShape.trans last.toShape

theorem Post.keep (out : Post b s t a d l) {q : PAddr} {n : Nat} {x : BitVec (8*n)}
    (word : Report.Word s.mem q n x) (child : apart (Slot.pa b a 0) 64 q n)
    (scratch : apart (physical (dest d)) 16 q n) : Report.Word t.mem q n x := by
  obtain ⟨_,first,last⟩ := out.writes
  exact last.keep (first.keep word child) scratch

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem run (h : Input b s a d l) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg allocReturn (s.own cpu)
      rows claimReturn (t.own cpu) ∧ Post b s t a d l := by
  have call := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ (prepare h)
  obtain ⟨t,body,done⟩ := Table.Claim.run (rsw := rsw) cpu hc bank p cov ram (ready h)
  rw [show jumpPc ((called s d l).regs.get 1) = claimReturn by
    change jumpPc claimReturn = claimReturn
    decide +kernel] at body
  exact ⟨t,call.append body,post h done⟩

theorem valid (h : Input b s a d l) :
    (contract (GF := GF) cpu b s a d l).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.AllocEntry.Claimed
