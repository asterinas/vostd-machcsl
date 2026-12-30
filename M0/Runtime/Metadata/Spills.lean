import M0.Runtime.Metadata.StackStores

/-! Saving registers after the stack adjustment preserves the caller's
values at all listed slots, provided the slots are disjoint and SP
itself is excluded. No particular frame size or register set is fixed. -/
namespace M0.Runtime.Metadata.StackStores
open MachCSL M0.Early Allocation Borrow

theorem spill {m : Memory} (r : RegMap) (sp : PAddr) (xs : Saves)
    (space : Walk.StackSpace m)
    (ready : (xs.map fun x => sp + x.2.signExtend 64).all (fun v =>
      decide (legal v 8 imageBank = true ∧
        (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) = true)
    (apart : (xs.map fun x => sp + x.2.signExtend 64).Pairwise disjoint)
    (skip : ∀ i ∈ xs, i.1 ≠ 2) :
    ∀ i ∈ xs, PadIntegral.Read imageBank (install m (assignments (r.set 2 sp) xs))
      (sp + i.2.signExtend 64) 8 (r.get i.1) := by
  have eq : (assignments (r.set 2 sp) xs).map Prod.fst =
      xs.map (fun x => sp + x.2.signExtend 64) := by
    rw [assignments,List.map_map]
    rfl
  rw [← eq] at ready apart
  have cells := StackStores.ready (assignments (r.set 2 sp) xs) space ready
  intro i hi
  have hit : ((r.set 2 sp).get 2 + i.2.signExtend 64,(r.set 2 sp).get i.1) ∈
      assignments (r.set 2 sp) xs := List.mem_map_of_mem
        (f := fun x : BitVec 5 × BitVec 12 =>
          ((r.set 2 sp).get 2 + x.2.signExtend 64,(r.set 2 sp).get x.1)) hi
  have word := Borrow.saved cells apart _ hit
  have eq : (r.set 2 sp).get i.1 = r.get i.1 := by
    simp only [RegMap.get,RegMap.set,ite_eq_right (skip i hi)]
  rw [eq] at word
  exact ⟨(cells _ (List.mem_map_of_mem hit)).1,word⟩

end M0.Runtime.Metadata.StackStores
