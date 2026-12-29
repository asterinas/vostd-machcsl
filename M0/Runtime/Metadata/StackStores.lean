import M0.Runtime.Metadata.Borrow.Walk.Link
import M0.Runtime.Metadata.Borrow.Segment.Stores

/-! A sequence of doubleword stores has a bounded write footprint,
even if the stored values depend on the running platform. Only the
locations are evaluated when discharging the static stack checks. -/
namespace M0.Runtime.Metadata.StackStores
open MachCSL M0.Early Allocation Borrow
open PadIntegral (Read)

variable {m : Memory}

theorem ready (xs : Stores) (h : Walk.StackSpace m)
    (ok : (xs.map Prod.fst).all (fun v => decide (legal v 8 imageBank = true ∧
      (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) =
      true := by kernel_rfl) : CanStore m xs := by
  intro v hv
  obtain ⟨legal,slot⟩ := of_decide_eq_true (List.all_eq_true.mp ok _ hv)
  exact ⟨legal,h slot⟩

theorem footprint (m : Memory) (xs : Stores) (base : PAddr) (size : Nat)
    (bounds : (xs.map Prod.fst).all (fun v => decide (base.toNat ≤ (physical v).toNat ∧
      (physical v).toNat+8 ≤ base.toNat+size)) = true := by kernel_rfl) :
    Writes m (install m xs) base size := by
  refine ⟨installed _ _,?_⟩
  intro p k x old sep
  apply preserve xs old
  intro item hit
  have proof := of_decide_eq_true (List.all_eq_true.mp bounds _ (List.mem_map_of_mem hit))
  unfold apart at *
  omega

theorem read {xs : Stores} (slots : CanStore m xs)
    (sep : (xs.map Prod.fst).Pairwise disjoint) (i : Nat) (va v : PAddr)
    (slot : xs[i]? = some (va,v) := by rfl) : Read imageBank (install m xs) va 8 v :=
  let hit := List.mem_of_getElem? slot
  ⟨(slots _ (List.mem_map_of_mem hit)).1,saved slots sep _ hit⟩

end M0.Runtime.Metadata.StackStores
