import M0.Runtime.Kspace.Table.Replenish.Cycle.Output

/-! Account for individual children of a partially filled table. A page
allocated from a remaining pool is physically disjoint from every
earlier page, including pages allocated by a different pool. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)
open Cached (Fresh Disjoint pending remainder)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {root a z old : PAddr} {r : FreeRAM}
    {xs ys : List PAddr} {y : View} {k : Nat} {inv : Cached.Inventory}

theorem beforeTake (free : M0.available (r.takeRange a 4096).free z 4096) :
    M0.available r.free z 4096 ∧ apart a 4096 z 4096 := by
  refine ⟨fun j lo hi => (free j lo hi).1,?_⟩
  unfold apart
  by_cases le : a.toNat ≤ z.toNat
  · have pos := (free z.toNat (Nat.le_refl _) (by omega)).2
    omega
  by_cases hi : z.toNat + 4096 ≤ a.toNat
  · exact .inr hi
  have pos := (free a.toNat (by omega) (by omega)).2
  omega

theorem beforeList (free : M0.available (remainder r xs).free z 4096) :
    M0.available r.free z 4096 ∧ ∀ a ∈ xs, apart a 4096 z 4096 := by
  induction xs generalizing r with
  | nil => exact ⟨free,by simp⟩
  | cons a xs ih =>
    obtain ⟨later,sep⟩ := ih (r := r.takeRange a 4096) free
    obtain ⟨original,head⟩ := beforeTake later
    exact ⟨original,fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ head) (sep x)⟩

structure Children (b : BootConfig) (root : PAddr) (r : FreeRAM) (xs : List PAddr) : Prop where
  distinct : Disjoint xs
  page : ∀ z ∈ xs, Fresh b root r z ∧ Slot.Frame b z

namespace Children

theorem fits (h : Children b root r xs) (mem : z ∈ xs) : Encode.Fits z := by
  obtain ⟨fresh,frame⟩ := h.page z mem
  exact Encode.Fits.mapped fresh.2.1.mapped frame.aligned

theorem nodup (h : Children b root r xs) : xs.Nodup :=
  List.Pairwise.imp (fun {a z} sep eq => by subst z; unfold apart at sep; omega) h.distinct

theorem append (left : Children b root r xs) (right : Children b root (remainder r xs) ys) :
    Children b root r (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨left.distinct,right.distinct,?_⟩,?_⟩
  · intro a ha z hz
    exact (beforeList (r := r) (xs := xs) (right.page z hz).1.2.2).2 a ha
  intro z hz
  rcases List.mem_append.mp hz with mem | mem
  · exact left.page z mem
  obtain ⟨⟨diff,region,free⟩,frame⟩ := right.page z mem
  exact ⟨⟨diff,region,(beforeList (r := r) (xs := xs) free).1⟩,frame⟩

theorem batch (h : Cached.Refilled b root r a old y) : Children b root r (a :: pending a) := by
  refine ⟨List.pairwise_cons.mpr ⟨?_,Cached.separated h.frame⟩,
    fun z mem => ⟨h.fresh z mem,(Cached.batchPage h.frame mem).1⟩⟩
  intro z mem
  have lt := (Pages.pos h.frame (Nat.le_refl _) (List.mem_reverse.mp mem)).1
  have al := h.frame.frame.aligned
  have cl := (Cached.batchPage h.frame (List.mem_cons_of_mem _ mem)).1.aligned
  exact .inl (by omega)

theorem take (h : Children b root r xs) (k : Nat) : Children b root r (xs.take k) :=
  ⟨h.distinct.sublist (List.take_sublist ..),fun z mem => h.page z (List.mem_of_mem_take mem)⟩

end Children

theorem used (inv : Cached.Inventory) (k : Nat) :
    (Cached.spend inv k).used = (inv.pending.take k).reverse ++ inv.used := by
  induction k generalizing inv with
  | zero => simp [Cached.spend]
  | succ k ih =>
    rcases inv with ⟨r,_ | ⟨a,xs⟩,used,old⟩
    · simp [Cached.spend]
    simp only [Cached.spend,ih,List.take_succ_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append]

end M0.Runtime.Kspace.Table.Replenish.Cycle
