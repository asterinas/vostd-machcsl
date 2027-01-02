import M0.Runtime.Kspace.Table.AllocEntry.Success.Resume
import M0.Runtime.Kspace.Table.Claim.Memory

/-! Every operation after the allocator returns writes either below
the live spills, in the child's own descriptor, or to one of the two
fields updated by the final publication. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {root a q : PAddr} {d width : Nat} {m t z : Memory}

theorem between :
    initStackPA.toNat + initStackSize ≤ initRoPA.toNat ∧
    initRoPA.toNat ≤ (physical KA.preemptInfo).toNat ∧
    (physical KA.preemptInfo).toNat + 4 ≤ M0.Runtime.Input.Tail.apPA.toNat := by decide +kernel

theorem slotsApart (p : Plan b) (parent : Slot.Frame b root) (child : Slot.Frame b a)
    (diff : a ≠ root) : apart (Slot.pa b a 0) 64 (Slot.pa b root 0) 64 := by
  have distinct : a.toNat ≠ root.toNat := fun eq => diff (BitVec.eq_of_toNat_eq eq)
  have here := (parent.position p).1
  have there := (child.position p).1
  unfold apart
  rw [parent.pa_eq p 0 (by decide),child.pa_eq p 0 (by decide)]
  omega

theorem scratch (r : Room d) :
    (physical (Claimed.dest d)).toNat + 16 ≤ (spill d).toNat := by
  rw [(Claimed.stackOK r).start,r.base]
  omega

theorem encoder (r : Room d) (lo : 16 ≤ d) :
    (EncodeChild.start d).toNat + 16 ≤ (spill d).toNat := by
  have cap := r.upper
  have al := r.aligned
  rw [EncodeChild.start,(Slots.slot (d-16) (by omega) (by omega)).2,r.base]
  omega

theorem copyStack (r : Room d) :
    (Install.copyAt d).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
  rw [Install.copyAt,r.frame.second]
  have := stackBound r
  omega

theorem copy (r : Room d) : (Install.copyAt d).toNat + 8 ≤ initRoPA.toNat :=
  Nat.le_trans (copyStack r) between.1

theorem Preserved.trans (x : Preserved b root d m t) (y : Preserved b root d t z) :
    Preserved b root d m z :=
  ⟨x.toShape.trans y.toShape,fun word kept => y.keep (x.keep word kept) kept⟩

theorem Preserved.stack (p : Plan b) (parent : Slot.Frame b root) (r : Room d)
    (w : Writes m t q width) (low : q.toNat + width ≤ (spill d).toNat) :
    Preserved b root d m t := by
  have stop := r.endBound
  have start := parent.afterDataAt p 0 (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := between
  refine ⟨w.toShape,?_⟩
  intro addr n x word held
  apply w.keep word
  apply Or.inl
  rcases held with stack | root | ⟨rfl,rfl⟩ <;> omega

theorem Preserved.child (p : Plan b) (parent : Slot.Frame b root) (child : Slot.Frame b a)
    (diff : a ≠ root) (w : Writes m t q width)
    (lo : (Slot.pa b a 0).toNat ≤ q.toNat)
    (hi : q.toNat + width ≤ (Slot.pa b a 0).toNat + 64) : Preserved b root d m t := by
  have start := child.afterDataAt p 0 (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := between
  have sep := slotsApart p parent child diff
  unfold apart at sep
  refine ⟨w.toShape,?_⟩
  intro addr n x word held
  apply w.keep word
  unfold apart
  rcases held with stack | root | ⟨rfl,rfl⟩ <;> omega

theorem effectApart (p : Plan b) (parent : Slot.Frame b root) (r : Room d)
    (ok : Protected b root d q width) :
    apart (Install.copyAt d) 8 q width ∧ apart (Slot.pa b root 0) 2 q width := by
  have start := parent.afterDataAt p 0 (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := between
  have limit := stackBound r
  unfold apart Install.copyAt
  rw [r.frame.second]
  rcases ok with stack | root | ⟨rfl,rfl⟩ <;> omega

end M0.Runtime.Kspace.Table.AllocEntry.Success
