import M0.Runtime.Kspace.Cache.Refill.Spec
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! The three nested frames use 48, 144 and 192 bytes. The spill
ranges and one-byte tag are disjoint, regardless of caller depth. -/
namespace M0.Runtime.Kspace.Cache.Refill.Room
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {d : Nat} (r : Room d)
include r

theorem pool : Slots.Area (d-192) 80 64 Pool.Save.slots :=
  Slots.area _ _ _ _ (by have := r.align; omega)
    (by have := r.low; have := r.upper; omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem alloc :
    Callee.Frame.Layout Pool.Miss.Frame.frameSize (localSP d) ∧
      (localFirst d).toNat + 104 = initStackPA.toNat + (d-192) := by
  have := r.align
  have := r.low
  have := r.upper
  obtain ⟨layout,first⟩ := Pool.Transfer.allocationLayout (d-384) (by omega) (by omega)
  refine ⟨layout,?_⟩
  rw [localFirst,localSP,first]
  omega

theorem poolStep : allocatorSP d + Pool.frameShift = poolSP d := by
  change Stack.addr (d-48) + (-BitVec.ofNat 64 144) = Stack.addr (d-192)
  rw [Stack.minus (by have := r.low; omega),Nat.sub_sub]

theorem localStep : poolSP d + Pool.Miss.frameShift = localSP d := by
  change Stack.addr (d-192) + (-BitVec.ofNat 64 192) = Stack.addr (d-384)
  rw [Stack.minus (by have := r.low; omega),Nat.sub_sub]

theorem tag : legal (poolSP d + 8) 1 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (stamp d) 8 = true ∧
    (stamp d).toNat = initStackPA.toNat + (d-192+8) := by
  have := r.align
  have := r.low
  have := r.upper
  have slot := Slots.slot (d-192+8) (by omega) (by omega)
  rw [← Stack.plus] at slot
  refine ⟨?_,slot.1.2,slot.2⟩
  have big : legal (poolSP d + 8) 8 imageBank = true := slot.1.1
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,RamBank.contains,
    Nat.mod_one] at big ⊢
  exact ⟨⟨⟨big.1.1.1,True.intro⟩,True.intro⟩,big.2.1,by omega⟩

theorem bound : (stamp d).toNat + 1 ≤ (poolFirst d).toNat ∧
    (poolFirst d).toNat + 64 ≤ (Request.first d).toNat ∧
    (Request.first d).toNat + 40 ≤ initRoPA.toNat := by
  unfold poolFirst
  rw [r.tag.2.2,r.pool.start]
  have := r.low
  have := r.endAt
  exact ⟨by omega,by omega,r.below⟩

end M0.Runtime.Kspace.Cache.Refill.Room
