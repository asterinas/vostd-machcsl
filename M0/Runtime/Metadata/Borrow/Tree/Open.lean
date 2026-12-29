import M0.Runtime.Metadata.Borrow.Tree.Slot
import M0.Runtime.Metadata.Borrow.Descend.Link
import M0.Runtime.Metadata.Borrow.Lookup.Link

/-! Open an empty pointer slot. The caller chooses after running the
allocator whether to give back zero or to attach a fresh, cleared page.
The closing wand retains all sibling subtrees in both cases. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL M0.Early Allocation
open Rust.PostFdt (words)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {α : Type}

def material [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (pa : PAddr) : Option PAddr → IProp GF
  | none => slot pa 0
  | some a => iprop(slot pa (Encode.encoded a 0) ∗ words a 512 (fun _ => 0))

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem rootOpen :
    Traversal.ranges (GF := GF) ⊢ bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) 0 ∗
      (∀ x : Option PAddr, material Lookup.rootPA x -∗ own (x.map empty)) := by
  have raw : Traversal.ranges (GF := GF) ⊢ slot Lookup.rootPA 0 ∗
      (∀ v : PAddr, slot Lookup.rootPA v -∗ Traversal.marked 448 v) :=
    Traversal.rootSlotUpdate (i := 448) (by decide) (by decide)
  apply raw.trans
  iintro ⟨Hp,Hclose⟩
  isplitl [Hp]
  · unfold slot
    iexact Hp
  iintro %x Hnew
  cases x with
  | none =>
    simp only [Option.map_none,own,pointer,child,material]
    isplitl [Hnew Hclose]
    · iapply Hclose
      iexact Hnew
    iempintro
  | some a =>
    simp only [Option.map_some,own,pointer,child,material,show (empty a : Top).page = a from rfl]
    icases Hnew with ⟨Hword,Hpage⟩
    isplitl [Hword Hclose]
    · iapply Hclose
      iexact Hword
    unfold topPage
    iapply (emptyPage middlePage a).2
    iexact Hpage

private theorem fresh (describe : Table α → IProp GF) (create : PAddr → Table α)
    (base : ∀ a, (create a).page = a)
    (clear : ∀ a, words a 512 (fun _ => 0) ⊢ describe (create a))
    (pa : PAddr) (x : Option PAddr) : material pa x ⊢ link describe pa (x.map create) := by
  cases x with
  | none => exact (linkNone ..).2
  | some a =>
    simp only [material,Option.map_some,link,pointer,child,base]
    exact sep_mono_right (clear a)

theorem childOpen (describe : Table α → IProp GF) (create : PAddr → Table α)
    (base : ∀ a, (create a).page = a)
    (clear : ∀ a, words a 512 (fun _ => 0) ⊢ describe (create a))
    (t : Branch α) {i : Nat} (hi : i < 512) (miss : t.get i = none) :
    upper describe t ⊢ bytesPointsTo (wordAt t.page i) 8 (DFrac.own 1) 0 ∗
      (∀ x : Option PAddr, material (wordAt t.page i) x -∗
        upper describe (t.store i (x.map create))) := by
  have openSlot := upperSlot describe t hi
  rw [miss] at openSlot
  apply openSlot.trans
  iintro ⟨Hslot,Hclose⟩
  isplitl [Hslot]
  · have start : link describe (wordAt t.page i) none ⊢
        bytesPointsTo (wordAt t.page i) 8 (DFrac.own 1) 0 := (linkNone ..).1
    iapply start
    iexact Hslot
  iintro %x Hnew
  iapply Hclose
  iapply fresh describe create base clear _ x
  iexact Hnew

end M0.Runtime.Metadata.Borrow.Tree
