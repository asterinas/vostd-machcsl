import M0.Runtime.Kspace.Pool.Detach.Effects

/-! Lift the detached links to the representation of the entire
remaining list. All untouched nodes retain their precise predecessor
and successor. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field totalPA)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}
    {n : Memory}

theorem remaining (p : Plan b) (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Lists.Chain b (detach base b k a xs s.mem) k id 0 xs := by
  cases xs with
  | nil => trivial
  | cons y ys =>
    have rest := h.bucket.chain.2
    obtain ⟨free,unique⟩ := List.nodup_cons.mp h.bucket.nodup
    have diff : a ≠ y := fun eq => free (eq.symm ▸ List.mem_cons_self)
    have update := effect l s.mem
    refine ⟨rest.1.change (backWord l h) ?_,rest.2.transport ?_⟩
    · intro j x w hi idx
      exact descriptor p h update rest.1.frame diff w hi (fun _ _ _ => .inr idx)
    intro u mem frame j x w hi
    have other : a ≠ u := fun eq => free (List.mem_cons_of_mem _ (eq.symm ▸ mem))
    have prior : y ≠ u := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ mem)
    exact descriptor p h update frame other w hi (by
      intro z zs eq
      exact .inl ((List.cons.inj eq).1 ▸ prior))

theorem bucket (p : Plan b) (l : Bounds b k a xs base cap) (h : Ready b s req k a xs id base cap) :
    Insertion.Bucket b (detach base b k a xs s.mem) base k id xs :=
  ⟨headerWord l h,tailWord l h p,lengthWord l h,labelWord l h,(List.nodup_cons.mp h.bucket.nodup).2,
    remaining p l h⟩

end M0.Runtime.Kspace.Pool.Detach
