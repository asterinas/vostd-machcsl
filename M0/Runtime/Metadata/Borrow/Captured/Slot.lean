import M0.Memory.Init.InitMemEarly
import M0.Runtime.Metadata.Borrow.Captured.Levels

/-! Extract a doubleword for a load or a store and recover the remaining
table with exactly one entry changed. The replacement value is chosen
after the access, since it can depend on the next allocation. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Allocation
open Rust.PostFdt (words)
open Iris Iris.BI Iris.ProofMode

def setWord (f : Nat → PAddr) (i : Nat) (v : PAddr) : Nat → PAddr :=
  fun j => if j = i then v else f j

theorem setWord_same (f : Nat → PAddr) (i : Nat) : setWord f i (f i) = f := by
  funext j
  by_cases eq : j = i <;> simp [setWord,eq]

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem tableSlot (a : PAddr) (f : Nat → PAddr) {i n : Nat} (hi : i < n) :
    words (GF := GF) a n f ⊢ bytesPointsTo (wordAt a i) 8 (DFrac.own 1) (f i) ∗
      (∀ x : PAddr, bytesPointsTo (wordAt a i) 8 (DFrac.own 1) x -∗
        words a n (setWord f i x)) := by
  let cell := fun (g : Nat → PAddr) (j : Nat) =>
    bytesPointsTo (GF := GF) (wordAt a j) 8 (DFrac.own 1) (g j)
  let rest := fun g => iprop% [∗list] k ↦ j ∈ List.range n, if k = i then emp else cell g j
  have split (g : Nat → PAddr) : words (GF := GF) a n g ⊣⊢ iprop(cell g i ∗ rest g) :=
    BigSepL.bigSepL_delete_cond (Φ := fun _ j => cell g j) (List.getElem?_range hi)
  have same (x : PAddr) : rest f ⊢ rest (setWord f i x) := by
    apply BigSepL.bigSepL_mono
    intro k j hk
    obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.getElem_range hlt]
    by_cases eq : k = i
    · rw [ite_eq_left eq,ite_eq_left eq]
    simp only [ite_eq_right eq,cell,setWord]
    exact .rfl
  apply (split f).1.trans
  iintro ⟨Hslot,Hrest⟩
  iframe Hslot
  iintro %x Hx
  iapply (split (setWord f i x)).2
  have updated : cell (setWord f i x) i = bytesPointsTo (GF := GF) (wordAt a i) 8 (DFrac.own 1) x :=
    by simp [cell,setWord]
  rw [updated]
  iframe Hx
  iapply same x $$ Hrest

set_option maxRecDepth 8192 in
theorem zeroSlot (a : PAddr) {i : Nat} (hi : i < 512) :
    block (GF := GF) a 4096 (fun _ => 0) ⊢ bytesPointsTo (wordAt a i) 8 (DFrac.own 1) 0 ∗
      (∀ x : PAddr, bytesPointsTo (wordAt a i) 8 (DFrac.own 1) x -∗
        words a 512 (setWord (fun _ => 0) i x)) :=
  (zero_words a 512).trans (tableSlot a _ hi)

end M0.Runtime.Metadata.Borrow.Captured
