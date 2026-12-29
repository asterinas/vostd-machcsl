import M0.Runtime.Metadata.Borrow.Tree.Frames
import M0.Runtime.Metadata.Borrow.Tree.Read

/-! Expose all four words of the selected walk simultaneously.
Only a new leaf word may be returned. The non-leaves and siblings
are kept exactly as they were before the walk. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def cells (t : Top) (u : Middle) (f : Leaf) (va x : PAddr) : IProp GF := iprop%
  bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) (Encode.encoded t.page 0) ∗
  bytesPointsTo (wordAt t.page (index3 va)) 8 (DFrac.own 1) (Encode.encoded u.page 0) ∗
  bytesPointsTo (wordAt u.page (index2 va)) 8 (DFrac.own 1) (Encode.encoded f.page 0) ∗
  bytesPointsTo (wordAt f.page (index1 va)) 8 (DFrac.own 1) x

private theorem presentSlot {α : Type} (describe : Table α → IProp GF)
    {t : Branch α} {u : Table α} {i : Nat} (hi : i < 512) (hit : t.get i = some u) :
    upper describe t ⊢
      (bytesPointsTo (wordAt t.page i) 8 (DFrac.own 1) (Encode.encoded u.page 0) ∗ describe u) ∗
      (∀ v : Table α, bytesPointsTo (wordAt t.page i) 8 (DFrac.own 1) (Encode.encoded v.page 0) ∗
        describe v -∗ upper describe (t.store i (some v))) := by
  have view := upperSlot describe t hi
  rw [hit] at view
  simp only [link,slot,pointer,child] at view
  apply view.trans
  iintro ⟨Hx,Hclose⟩
  iframe Hx
  iintro %v Hy
  iapply Hclose
  iexact Hy

omit [Board] [CurCtx] in
private theorem pageOfStore {α : Type} (t : Table α) (j : Nat) (x : α) :
    (t.store j x).page = t.page := rfl

variable {b : BootConfig} {m : Model} {va : PAddr} {t : Top} {u : Middle} {f : Leaf}

theorem Frames.expose (path : Frames b m va t u f) :
    own (GF := GF) m ⊢ cells t u f va (lookup m va) ∗
      (∀ x : PAddr, cells t u f va x -∗ own (putValue t u f va x)) := by
  rw [path.entry,path.root]
  have topView := presentSlot (GF := GF) Tree.middlePage (slotBound va 27) path.middle
  unfold Tree.middlePage at topView
  have midView := presentSlot (GF := GF) Tree.leafPage (slotBound va 18) path.last
  have leafView := leafSlot (GF := GF) f (slotBound va 9)
  simp only [own,pointer,child,cells,index3,index2,index1,Tree.topPage,Tree.middlePage,putValue,putLeaf,putMiddle]
  iintro ⟨Hroot,Htop⟩
  icases markedRead (Encode.encoded t.page 0) $$ Hroot with ⟨H3,HrootClose⟩
  icases topView $$ Htop with ⟨⟨H2,Hmid⟩,HtopClose⟩
  icases midView $$ Hmid with ⟨⟨H1,Hleaf⟩,HmidClose⟩
  icases leafView $$ Hleaf with ⟨H0,HleafClose⟩
  unfold slot
  isplitl [H0 H1 H2 H3]
  · iframe H3 H2 H1 H0
  iintro %x ⟨H3,H2,H1,H0⟩
  simp only [pageOfStore]
  isplitl [H3 HrootClose]
  · iapply HrootClose
    iexact H3
  iapply HtopClose
  simp only [pageOfStore]
  isplitl [H2]
  · iexact H2
  iapply HmidClose
  simp only [pageOfStore]
  isplitl [H1]
  · iexact H1
  iapply HleafClose
  iexact H0

end M0.Runtime.Metadata.Borrow.Tree
