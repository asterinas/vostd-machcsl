import M0.Runtime.Metadata.Borrow.Traversal.Spec
import M0.Runtime.Metadata.Borrow.Captured.Slot

/-! The descriptor loop can borrow a root entry from the DFS ranges
and return either its original value or a newly installed pointer. -/
namespace M0.Runtime.Metadata.Borrow.Traversal
open MachCSL M0.Early Allocation
open Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- The direct-map slot at 256 and the kernel slot at 511 remain in
the translation token. Index the intermediate range relative to 257. -/
theorem rootSlotAt (f : Nat → PAddr) {i : Nat} (lo : 257 ≤ i) (hi : i < 511) :
    ranges (GF := GF) f ⊢
      bytesPointsTo (wordAt KA.rootPageTable i) 8 (DFrac.own 1) (f (i-257)) ∗
      (∀ x : PAddr, bytesPointsTo (wordAt KA.rootPageTable i) 8 (DFrac.own 1) x -∗
        ranges (Captured.setWord f (i-257) x)) := by
  have mem : i - 257 < Skip.secondCount := by unfold Skip.secondCount; omega
  have addr : wordAt KA.rootPageTable i = wordAt Skip.secondBase (i-257) := by
    unfold wordAt
    rw [show 8 * i = 0x808 + 8 * (i - 257) by omega]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  rw [addr]
  unfold ranges
  iintro ⟨Hlo,Hhi,Hpages⟩
  icases Captured.tableSlot Skip.secondBase f mem $$ Hhi with ⟨Hp,Hclose⟩
  iframe Hp
  iintro %x Hp
  iframe Hlo Hpages
  iapply Hclose
  iframe Hp

def marked (i : Nat) (x : PAddr) : IProp GF :=
  ranges (Captured.setWord Skip.empty (i-257) x)

theorem rootSlotUpdate {i : Nat} (lo : 257 ≤ i) (hi : i < 511) :
    ranges (GF := GF) ⊢ bytesPointsTo (wordAt KA.rootPageTable i) 8 (DFrac.own 1) 0 ∗
      (∀ x : PAddr, bytesPointsTo (wordAt KA.rootPageTable i) 8 (DFrac.own 1) x -∗ marked i x) :=
  rootSlotAt Skip.empty lo hi

theorem marked_zero (i : Nat) : marked (GF := GF) i 0 = ranges := by
  unfold marked
  rw [show (0 : PAddr) = Skip.empty (i-257) by rfl,Captured.setWord_same]

theorem rootSlot {i : Nat} (lo : 257 ≤ i) (hi : i < 511) :
    let pte := bytesPointsTo (GF := GF) (KA.rootPageTable + BitVec.ofNat 64 (8 * i)) 8 (DFrac.own 1) 0
    ranges ⊢ pte ∗ (pte -∗ ranges) := by
  dsimp only
  rw [show KA.rootPageTable + BitVec.ofNat 64 (8 * i) = wordAt KA.rootPageTable i from rfl]
  apply (rootSlotUpdate lo hi).trans
  iintro ⟨Hp,Hclose⟩
  iframe Hp
  iintro Hp
  rw [← marked_zero i]
  iapply Hclose
  iframe Hp

end M0.Runtime.Metadata.Borrow.Traversal
