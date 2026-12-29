import M0.DeviceTree.Node.CpuSource

/-! Memory required on the first call to the boot page table borrower.
These words are distinct from the stack that CPU enumeration replaces. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL M0.Early M0.Mapped Allocation
open Report (Word)

/-- The allocator dispatch reads the upper bound before the descriptor
mapping is published. It is still zero on the first borrow. -/
def trackingPA : PAddr := KA.highPA KA.maxPaddr
def trackingStartPA : PAddr := KA.highPA KA.minPaddr

/-- The public size and the locked pool are separate ELF objects. Only
the lock, 32 lists and aggregate size belong to the pool itself. -/
def buddySizePA : PAddr := KA.highPA KA.globalPoolSize
def buddyLockPA : PAddr := KA.highPA KA.globalPool
def buddyListsPA : PAddr := buddyLockPA + 8
def buddyTableBytes : Nat := 32 * 32
def buddyListBytes : Nat := buddyTableBytes + 8
def buddyPoolBytes : Nat := 8 + buddyListBytes

/-- The nonzero list identifier source lies outside the cleared BSS. -/
def listIdPA : PAddr := KA.highPA KA.listId

structure FirstCells (m : Memory) : Prop where
  lock : Word m (KA.highPA KA.bootTable) 4 0
  dismiss : Word m (KA.highPA KA.bootDismissed) 1 0
  empty : Word m (KA.highPA KA.bootTable + 8) 8 0
  tracking : Word m trackingPA 8 0
  lower : Word m trackingStartPA 8 0
  size : Word m buddySizePA 8 0
  buddy : Word m buddyLockPA buddyPoolBytes 0
  listId : Word m listIdPA 8 1

namespace FirstCells

variable {m rest : Memory} {xs : Bytes}

inductive field : PAddr → Nat → Prop where
  | lock : field (KA.highPA KA.bootTable) 4
  | dismiss : field (KA.highPA KA.bootDismissed) 1
  | empty : field (KA.highPA KA.bootTable + 8) 8
  | tracking : field trackingPA 8
  | lower : field trackingStartPA 8
  | size : field buddySizePA 8
  | buddy : field buddyLockPA buddyPoolBytes
  | listId : field listIdPA 8

theorem move (h : FirstCells m)
    (keep : ∀ {a k v}, field a k → Word m a k v → Word rest a k v) : FirstCells rest :=
  ⟨keep .lock h.lock,keep .dismiss h.dismiss,keep .empty h.empty,keep .tracking h.tracking,
    keep .lower h.lower,keep .size h.size,keep .buddy h.buddy,keep .listId h.listId⟩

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
