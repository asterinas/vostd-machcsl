import M0.DeviceTree.Node.CpuSource

/-! Memory required on the first call to the boot page table borrower.
These words are distinct from the stack that CPU enumeration replaces. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL M0.Early M0.Mapped Allocation
open Report (Word)

/-- The allocator dispatch reads the upper bound before the descriptor
mapping is published. It is still zero on the first borrow. -/
def trackingPA : PAddr := KA.highPA KA.maxPaddr

/-- The allocator's global size, lock, 32 lists and aggregate size
occupy a contiguous interval of cleared BSS. -/
def buddyPA : PAddr := KA.highPA KA.globalPoolSize
def buddySize : Nat := 0x418

/-- The nonzero list identifier source is in the initialized data
immediately following the CPU count, outside the cleared BSS. -/
def listIdPA : PAddr := KA.highPA KA.listId

structure FirstCells (m : Memory) : Prop where
  lock : Word m (KA.highPA KA.bootTable) 4 0
  dismiss : Word m (KA.highPA KA.bootDismissed) 1 0
  empty : Word m (KA.highPA KA.bootTable + 8) 8 0
  tracking : Word m trackingPA 8 0
  lower : Word m (trackingPA+8) 8 0
  buddy : Word m buddyPA buddySize 0
  listId : Word m listIdPA 8 1

namespace FirstCells

variable {m rest : Memory} {xs : Bytes}

inductive field : PAddr → Nat → Prop where
  | lock : field (KA.highPA KA.bootTable) 4
  | dismiss : field (KA.highPA KA.bootDismissed) 1
  | empty : field (KA.highPA KA.bootTable + 8) 8
  | tracking : field trackingPA 8
  | lower : field (trackingPA+8) 8
  | buddy : field buddyPA buddySize
  | listId : field listIdPA 8

theorem move (h : FirstCells m)
    (keep : ∀ {a k v}, field a k → Word m a k v → Word rest a k v) : FirstCells rest :=
  ⟨keep .lock h.lock,keep .dismiss h.dismiss,keep .empty h.empty,keep .tracking h.tracking,
    keep .lower h.lower,keep .buddy h.buddy,keep .listId h.listId⟩

theorem newStack (h : FirstCells (Node.Cpus.memory xs m)) (ys : Bytes) :
    FirstCells (Node.Cpus.memory ys m) := by
  apply h.move
  intro a k value cell old
  have miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a k ≠ true := by
    cases cell <;> decide +kernel
  exact (cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
    ((cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp old)

end FirstCells
end M0.Runtime.Metadata.Borrow
