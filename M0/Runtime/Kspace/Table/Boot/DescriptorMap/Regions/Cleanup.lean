import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Kernel
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Finish

/-! Recover the kernel search inputs after destroying the descriptor
cursor. Recursive unlock may visit arbitrarily many child tables. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

variable {b : BootConfig} {s v : State} {child : PAddr} {active : PAddr → Prop}

theorem Cleaned.space (h : Cleaned b s v child active) : Walk.StackSpace v.mem := by
  obtain ⟨_,_,drop,back,test⟩ := h.trace
  rw [test.mem]
  exact fun ok => back.edits.has (drop.space ok)

theorem Cleaned.kernel (h : Cleaned b s v child active) (p : Plan b)
    (inputs : KernelFields s.mem) : KernelFields v.mem := by
  obtain ⟨_,_,drop,back,test⟩ := h.trace
  rw [test.mem]
  apply inputs.move
  intro a k value slot old
  have after := Nat.le_trans (by decide +kernel : initStackPA.toNat + initStackSize ≤
    initRoPA.toNat) slot.bounds.1
  exact back.edits.keep p (drop.writes.keep old (.inl after))
    (Nat.le_trans (by decide +kernel) after) slot.bounds.2

theorem Cleaned.fields (h : Cleaned b s v child active) (p : Plan b)
    (inputs : KernelFields s.mem) : Regions.Fields v.mem :=
  .ofKernel (h.kernel p inputs)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
