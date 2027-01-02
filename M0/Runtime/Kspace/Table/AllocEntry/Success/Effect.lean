import M0.Runtime.Kspace.Table.AllocEntry.Success.Bounds

/-! A client can transport its own invariant through the seven edits.
The stack rule and the descriptor rule are separated so cache pages,
tracking limits and other allocator invariants need no instruction data. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {root a : PAddr} {d : Nat} {m t : Memory}

/-- The first five writes are independent of the parent's entry layout.
They end immediately after the child pointer is encoded. -/
theorem preserveClaim {m₁ m₂ m₃ m₄ : Memory} (p : Plan b) (r : Room d) (lo : 16 ≤ d)
    (child : Slot.Frame b a) (claim : Writes m m₁ (Slot.pa b a 0) 64)
    (temp : Writes m₁ m₂ (physical (Claimed.dest d)) 16)
    (lock : Writes m₂ m₃ (Table.Claim.flag b a) 4)
    (scalar : Writes m₃ m₄ (physical (Claimed.dest d)) 16)
    (save : Writes m₄ t (EncodeChild.start d) 16)
    {P : Memory → Prop} (initial : P m)
    (stack : ∀ {m t q k}, P m → Writes m t q k → q.toNat + k ≤ initStackPA.toNat + initStackSize → P t)
    (descriptor : ∀ {m t q k}, P m → Writes m t q k → (Slot.pa b a 0).toNat ≤ q.toNat →
      q.toNat + k ≤ (Slot.pa b a 0).toNat + 64 → P t) : P t := by
  have lower : (spill d).toNat ≤ initStackPA.toNat + initStackSize := by have := r.endBound; omega
  have scratchLow := Nat.le_trans (scratch r) lower
  have flag := Table.Claim.flagPos p child
  have child₁ := descriptor initial claim (Nat.le_refl _) (Nat.le_refl _)
  have result := stack child₁ temp scratchLow
  have locked := descriptor result lock (by omega) (by omega)
  have packed := stack locked scalar scratchLow
  exact stack packed save (Nat.le_trans (encoder r lo) lower)

theorem Effect.preserveWith (edits : Effect b root a d m t) (p : Plan b) (r : Room d)
    (lo : 16 ≤ d) (parent : Slot.Frame b root) (child : Slot.Frame b a)
    {P : Memory → Prop} (initial : P m)
    (stack : ∀ {m t q k}, P m → Writes m t q k → q.toNat + k ≤ initStackPA.toNat + initStackSize → P t)
    (descriptor : ∀ {m t z q k}, P m → Slot.Frame b z → ((z = root ∧ q.toNat + k ≤ (Slot.pa b z 0).toNat + 2) ∨ z = a) →
      Writes m t q k → (Slot.pa b z 0).toNat ≤ q.toNat →
      q.toNat + k ≤ (Slot.pa b z 0).toNat + 64 → P t) : P t := by
  obtain ⟨_,_,_,_,_,_,claim,temp,lock,scalar,save,index,count⟩ := edits.edits
  have encoded := preserveClaim p r lo child claim temp lock scalar save initial stack
    (fun before edit low high => descriptor before child (.inr rfl) edit low high)
  have copied := stack encoded index (copyStack r)
  exact descriptor copied parent (.inl ⟨rfl,Nat.le_refl _⟩) count (Nat.le_refl _) (by omega)

theorem Effect.preserve (edits : Effect b root a d m t) (p : Plan b) (r : Room d)
    (lo : 16 ≤ d) (parent : Slot.Frame b root) (child : Slot.Frame b a)
    {P : Memory → Prop} (initial : P m)
    (stack : ∀ {m t q k}, P m → Writes m t q k → q.toNat + k ≤ initStackPA.toNat + initStackSize → P t)
    (descriptor : ∀ {m t z q k}, P m → Slot.Frame b z → (z = root ∨ z = a) →
      Writes m t q k → (Slot.pa b z 0).toNat ≤ q.toNat →
      q.toNat + k ≤ (Slot.pa b z 0).toNat + 64 → P t) : P t :=
  edits.preserveWith p r lo parent child initial stack fun old frame selected write low high =>
    descriptor old frame (selected.imp And.left id) write low high

end M0.Runtime.Kspace.Table.AllocEntry.Success
