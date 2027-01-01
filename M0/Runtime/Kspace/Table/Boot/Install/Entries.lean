import M0.Runtime.Kspace.Table.Boot.Install.Spec

/-! Exact byte content after an increasing sequence of PTE writes.
The physical addresses, initial contents and first slot are independent.
The caller supplies the slot bounds when executing each store. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow DirectMap

def pages (f : Bytes) (first : Nat) (target : Nat → PAddr) (word : PAddr) (n : Nat) (exec : Bool := false) : Bytes :=
  match n with
  | 0 => f
  | i+1 => page (pages f first target word i exec) (i + first) (target i) word exec

theorem selectedPages (f : Bytes) (first : Nat) (target : Nat → PAddr) (word : PAddr) (i k : Nat) (exec : Bool := false) :
    Table.Enter.selected (pages f first target word i exec) k =
      if first ≤ k ∧ k < first + i then PageEntry.value (target (k-first)) (Leaf.byte word) exec
      else Table.Enter.selected f k := by
  induction i with
  | zero => rw [pages,ite_eq_right (by omega)]
  | succ i ih =>
    rw [pages,page,PTE.Write.selected,ih]
    by_cases eq : k = i + first
    · rw [ite_eq_left eq,ite_eq_left (by omega : first ≤ k ∧ k < first + (i+1)),
        show k-first = i by omega]
    simp only [ite_eq_right eq,show (first ≤ k ∧ k < first + (i+1)) ↔ (first ≤ k ∧ k < first + i) by omega]

theorem prefixSlot (target : Nat → PAddr) (word : PAddr) (i k : Nat) (exec : Bool := false) :
    Table.Enter.selected (pages (fun _ => 0) 0 target word i exec) k =
      if k < i then PageEntry.value (target k) (Leaf.byte word) exec else 0 := by
  rw [selectedPages (exec := exec),Table.Enter.selectedZero]
  simp

end M0.Runtime.Kspace.Table.Boot.Install
