import M0.Runtime.Kspace.Table.Replenish.Cycle.Children

/-! The physical children kept by the allocation proof are exactly the
pages named in the newly initialized interval of the root table. The
ordered list is reversed only for the separation-logic ownership. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)
open Cached (pending remainder)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def Installed (b : BootConfig) (root : PAddr) (i : Nat) (f : Bytes)
    (inv : Cached.Inventory) (out : Output) (stop : Nat := 512) : Prop :=
  ∃ xs : List PAddr, xs.length = stop - i ∧ out.page = Loop.fill f i xs ∧
    out.cache.used = xs.reverse ++ inv.used ∧ Children b root inv.pool xs

namespace Installed

variable {b : BootConfig} {root : PAddr} {i j : Nat} {f : Bytes} {xs : List PAddr}
    {inv post : Cached.Inventory} {out : Output} {y : View} {history : Refill.History}

theorem prepend {stop : Nat} (tail : Installed b root j (Loop.fill f i xs) post out stop)
    (first : Children b root inv.pool xs) (idx : i + xs.length = j) (bound : j ≤ stop)
    (saved : post.used = xs.reverse ++ inv.used) (pool : post.pool = remainder inv.pool xs) :
    Installed b root i f inv out stop := by
  obtain ⟨ys,len,wrote,held,children⟩ := tail
  rw [pool] at children
  refine ⟨xs ++ ys,?_,?_,?_,first.append children⟩
  · rw [List.length_append]; omega
  · rw [Loop.append,idx,wrote]
  rw [held,saved,List.reverse_append,List.append_assoc]

theorem more {stop : Nat} (hi : i+8 ≤ stop)
    (batch : Cached.Refilled b root inv.pool (selected y) inv.count (after y))
    (tail : Installed b root (i+8) (Cached.filled f i (selected y)) (drained inv y) out stop) :
    Installed b root i f inv out stop := by
  refine prepend (xs := selected y :: pending (selected y)) (j := i+8)
    (post := drained inv y) tail (.batch batch) ?_ (by omega) ?_ rfl
  · rw [List.length_cons,Cached.length]
  simp only [drained,Cached.finish,Cached.received,List.reverse_cons,List.append_assoc,
    List.singleton_append]

theorem final (hi : i < 512) (stop : 512 ≤ i+8)
    (batch : Cached.Refilled b root inv.pool (selected y) inv.count (after y)) :
    Installed b root i f inv (last i f inv y history) := by
  let xs := (pending (selected y)).take (511 - i)
  refine ⟨selected y :: xs,?_,rfl,?_,?_⟩
  · rw [List.length_cons,show xs.length = 511 - i by
      unfold xs; rw [List.length_take,Cached.length]; omega]
    omega
  · simp only [last,Cached.finalCache,used,Cached.received,xs,List.reverse_cons,
      List.append_assoc,List.singleton_append]
  exact (Children.batch batch).take (511 - i + 1)

theorem unchanged (h : Installed b root i f inv out) (before : j < i) :
    Enter.selected out.page j = Enter.selected f j := by
  obtain ⟨xs,_,wrote,_⟩ := h
  rw [wrote,Loop.unchanged (.inl before)]

end Installed
end M0.Runtime.Kspace.Table.Replenish.Cycle
