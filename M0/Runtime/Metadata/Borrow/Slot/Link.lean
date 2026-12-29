import M0.Runtime.Metadata.Borrow.Slot.Proof
import M0.Runtime.Metadata.Borrow.Tree.Translate
import M0.Runtime.Metadata.Claim.Dynamic

/-! A descriptor doubleword supports ordinary and reserved accesses
through the same translation token. Its data ownership stays with
the caller, separate from the page tables inside the token. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL Allocation M0.Mapped Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {b : BootConfig} {a : PAddr} {rsw : Nat → BitVec 2}

theorem dynamic (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Frame b a) (j : Nat) (hj : j < 8) :
    Claim.Dynamic cpu cfg (Tree.token (GF := GF) cpu b rsw) (va a j) (pa b a j) := by
  refine ⟨h.vaAligned j,h.inRam p ram j hj,h.paAligned p j hj,?_,?_⟩
  · rw [h.va_eq p cov j,h.cell_eq p j hj]
    exact Tree.translate cpu hc rsw p cov ram (h.pageBound p) (offsetBound b a hj)
      _ (Or.inr (Or.inl rfl)) rfl
  rw [h.va_eq p cov j,h.cell_eq p j hj]
  exact Tree.translate cpu hc rsw p cov ram (h.pageBound p) (offsetBound b a hj)
    _ (Or.inr (Or.inr (Or.inl rfl))) rfl

end M0.Runtime.Metadata.Borrow.Slot
