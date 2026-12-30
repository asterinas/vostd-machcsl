import M0.Runtime.Kspace.Cache.Request.Spec
import M0.Runtime.Metadata.Spills

/-! The allocator saves five doublewords in its 48-byte stack frame.
Bound these dynamically for any aligned stack depth. -/
namespace M0.Runtime.Kspace.Cache.Request
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer (Slots)
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u v : State} {a : PAddr}
variable {d : Nat} {old : PAddr} {xs : List PAddr} {m n : Memory} {q : RegMap}

namespace Room
variable (l : Room d)
include l

theorem area : Slots.Area (d-48) 8 40 Next.allocSave := by
  obtain ⟨al,lo,hi⟩ := l
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem endAt : (first d).toNat + 40 = initStackPA.toNat + d := by
  unfold first
  rw [l.area.start]
  have := l.lower
  omega

theorem below : (first d).toNat + 40 ≤ initRoPA.toNat := by
  rw [l.endAt]
  have hi : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  have := l.upper
  omega

theorem position (stack : q.get 2 = Stack.addr d) :
    Next.Request.frame q = Stack.addr (d-48) := by
  rw [Next.Request.frame,stack]
  exact Stack.minus l.lower

theorem savedSlots (stack : q.get 2 = Stack.addr d) :
    Next.Request.spills q = assignments (q.set 2 (Stack.addr (d-48))) Next.allocSave := by
  rw [Next.Request.spills,Next.Request.save,l.position stack]

theorem writable (stack : q.get 2 = Stack.addr d) (space : Walk.StackSpace m) :
    CanStore m (Next.Request.spills q) := by
  rw [l.savedSlots stack]
  exact StackStores.ready _ space l.area.ready

theorem footprint (stack : q.get 2 = Stack.addr d) :
    Writes m (install m (Next.Request.spills q)) (first d) 40 := by
  rw [l.savedSlots stack]
  exact StackStores.footprint _ _ _ _ l.area.bounds

theorem saved (stack : q.get 2 = Stack.addr d) (space : Walk.StackSpace m) :
    Restore.Saved q (Next.Request.frame q) (install m (Next.Request.spills q)) := by
  rw [l.position stack,l.savedSlots stack]
  exact StackStores.spill q _ _ space l.area.ready l.area.apart (by decide +kernel)

theorem disjoint (stack : q.get 2 = Stack.addr d) :
    ∀ x ∈ Next.allocSave, Hit.Outside (physical (Next.Request.frame q + x.2.signExtend 64)) 8 := by
  rw [l.position stack]
  intro x hx
  have bound := of_decide_eq_true (List.all_eq_true.mp l.area.bounds _
    (List.mem_map_of_mem hx))
  have below : (physical (Stack.addr (d-48) + x.2.signExtend 64)).toNat + 8 ≤ initRoPA.toNat :=
    Nat.le_trans bound.2 l.below
  exact ⟨.inr (Nat.le_trans below (by decide +kernel)),
    .inr (Nat.le_trans below (by decide +kernel)),.inr (Nat.le_trans below (by decide +kernel))⟩

end Room
end M0.Runtime.Kspace.Cache.Request
