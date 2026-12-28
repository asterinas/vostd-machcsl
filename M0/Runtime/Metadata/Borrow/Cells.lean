import M0.DeviceTree.Node.CpuSource

/-! Memory required on the first call to the boot page table borrower.
These words are distinct from the stack that CPU enumeration replaces. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL M0.Early M0.Mapped Allocation
open Report (Word)

structure FirstCells (m : Memory) : Prop where
  lock : Word m 0x8028c158 4 0
  dismiss : Word m 0x8028b820 1 0
  empty : Word m 0x8028c160 8 0

namespace FirstCells

variable {m rest : Memory} {xs : Bytes}

def field (a : PAddr) (k : Nat) :=
  (a = 0x8028c158 ∧ k = 4) ∨ (a = 0x8028b820 ∧ k = 1) ∨ (a = 0x8028c160 ∧ k = 8)

theorem move (h : FirstCells m)
    (keep : ∀ {a k}, field a k → Word m a k 0 → Word rest a k 0) : FirstCells rest :=
  ⟨keep (.inl ⟨rfl,rfl⟩) h.lock,keep (.inr (.inl ⟨rfl,rfl⟩)) h.dismiss,
    keep (.inr (.inr ⟨rfl,rfl⟩)) h.empty⟩

theorem newStack (h : FirstCells (Node.Cpus.memory xs m)) (ys : Bytes) :
    FirstCells (Node.Cpus.memory ys m) := by
  apply h.move
  intro a k cell old
  have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a k ≠ true := by
    rcases cell with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact (cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
    ((cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp old)

end FirstCells
end M0.Runtime.Metadata.Borrow
