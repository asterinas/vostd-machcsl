import M0.Runtime.Kspace.Table.AllocEntry.Success.Bounds

/-! A client can transport its own invariant through the seven edits.
The stack rule and the descriptor rule are separated so cache pages,
tracking limits and other allocator invariants need no instruction data. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {root a : PAddr} {d : Nat} {m t : Memory}

theorem Effect.preserveWith (edits : Effect b root a d m t) (p : Plan b) (r : Room d)
    (lo : 16 ≤ d) (parent : Slot.Frame b root) (child : Slot.Frame b a)
    {P : Memory → Prop} (initial : P m)
    (stack : ∀ {m t q k}, P m → Writes m t q k → q.toNat + k ≤ initRoPA.toNat → P t)
    (descriptor : ∀ {m t z q k}, P m → Slot.Frame b z → ((z = root ∧ q.toNat + k ≤ (Slot.pa b z 0).toNat + 2) ∨ z = a) →
      Writes m t q k → (Slot.pa b z 0).toNat ≤ q.toNat →
      q.toNat + k ≤ (Slot.pa b z 0).toNat + 64 → P t) : P t := by
  obtain ⟨_,_,_,_,_,_,claim,temp,lock,scalar,save,index,count⟩ := edits.edits
  have lower : (spill d).toNat ≤ initRoPA.toNat := by have := r.below; omega
  have scratchLow := Nat.le_trans (scratch r) lower
  have flag := Table.Claim.flagPos p child
  have child₁ := descriptor initial child (.inr rfl) claim (Nat.le_refl _) (Nat.le_refl _)
  have result := stack child₁ temp scratchLow
  have locked := descriptor result child (.inr rfl) lock (by omega) (by omega)
  have packed := stack locked scalar scratchLow
  have encoded := stack packed save (Nat.le_trans (encoder r lo) lower)
  have copied := stack encoded index (copy r)
  exact descriptor copied parent (.inl ⟨rfl,Nat.le_refl _⟩) count (Nat.le_refl _) (by omega)

theorem Effect.preserve (edits : Effect b root a d m t) (p : Plan b) (r : Room d)
    (lo : 16 ≤ d) (parent : Slot.Frame b root) (child : Slot.Frame b a)
    {P : Memory → Prop} (initial : P m)
    (stack : ∀ {m t q k}, P m → Writes m t q k → q.toNat + k ≤ initRoPA.toNat → P t)
    (descriptor : ∀ {m t z q k}, P m → Slot.Frame b z → (z = root ∨ z = a) →
      Writes m t q k → (Slot.pa b z 0).toNat ≤ q.toNat →
      q.toNat + k ≤ (Slot.pa b z 0).toNat + 64 → P t) : P t :=
  edits.preserveWith p r lo parent child initial stack fun old frame selected write low high =>
    descriptor old frame (selected.imp And.left id) write low high

end M0.Runtime.Kspace.Table.AllocEntry.Success
