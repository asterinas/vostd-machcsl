import M0.Runtime.Metadata.Mark.Table
import M0.Code.TableOnceImage
import M0.Code.LateImage

/-! Static kernel mapping inputs. This footprint omits unused rows
and the unrelated fields of EARLY_INFO. It can be framed through an
allocator, the direct map and all descriptor mapping iterations. -/
namespace M0.Runtime
open MachCSL M0.Early M0.Regions.Normalize M0.Rust.PostFdt Allocation Metadata
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace KernelFields

def offsetPA := KA.highPA KA.loadedOffset
def tableVA := KA.kernelPageTable
def tablePA := KA.highPA tableVA
def rcuPA := KA.highPA (KA.rcuMonitor + 120)
def length := BitVec.ofNat 64 (RegionLayout.pageBytes kernelBytes.toNat)
def record (i : Nat) := Report.info + 0x38 + BitVec.ofNat 64 (24 * i)

/-- These words predate the parser. The boot assembly writes the offset,
and the BSS clear supplies both words of the kernel page table Once. -/
inductive InitialWord : (a : PAddr) → (n : Nat) → BitVec (8*n) → Prop where
  | loaded : InitialWord offsetPA 8 KA.linked.offset
  | tableEmpty : InitialWord tablePA 8 0
  | tableFlag : InitialWord (tablePA+8) 4 0
  | rcu : InitialWord rcuPA 4 0

def Initial (m : Memory) : Prop :=
  ∀ {a n v}, InitialWord a n v → Word m a n v

inductive Field : PAddr → Nat → Prop where
  | loaded : Field offsetPA 8
  | tableEmpty : Field tablePA 8
  | tableFlag : Field (tablePA+8) 4
  | rcu : Field rcuPA 4
  | once : Field earlyPA 1
  | count : Field (Report.info + 0x3038) 8
  | first : Field (record 0 + 16) 1
  | second : Field (record 1 + 16) 1
  | kernel : Field (record 2 + 16) 1
  | start : Field (record 2) 8
  | size : Field (record 2 + 8) 8

end KernelFields

open KernelFields (Field record)

structure KernelFields (m : Memory) : Prop where
  loaded : Word m KernelFields.offsetPA 8 KA.linked.offset
  tableEmpty : Word m KernelFields.tablePA 8 0
  tableFlag : Word m (KernelFields.tablePA+8) 4 0
  rcu : Word m KernelFields.rcuPA 4 0
  once : Word m earlyPA 1 2
  count : Word m (Report.info + 0x3038) 8 6
  first : Word m (record 0 + 16) 1 1
  second : Word m (record 1 + 16) 1 8
  kernel : Word m (record 2 + 16) 1 4
  start : Word m (record 2) 8 KA.linked.physBase
  size : Word m (record 2 + 8) 8 KernelFields.length

namespace KernelFields

variable {b : BootConfig} {m t : Memory}

theorem ofTable (table : Mark.Table (layoutFor b).regions m)
    (initial : Initial m) : KernelFields m := by
  have first := table.entries.2 ⟨0,show 0 < 6 by decide⟩
  have second := table.entries.2 ⟨1,show 1 < 6 by decide⟩
  obtain ⟨start,size,tag⟩ := table.entries.2 ⟨2,show 2 < 6 by decide⟩
  change Word m (record 2 + 8) 8 (BitVec.ofNat 64
    (KA.linked.physBase.toNat + RegionLayout.pageBytes kernelBytes.toNat -
      KA.linked.physBase.toNat)) at size
  rw [Nat.add_sub_cancel_left] at size
  exact ⟨initial .loaded,initial .tableEmpty,initial .tableFlag,initial .rcu,
    table.once,table.entries.1,first.2.2,second.2.2,tag,start,size⟩

theorem move (h : KernelFields m)
    (keep : ∀ {a k v}, Field a k → Word m a k v → Word t a k v) : KernelFields t :=
  ⟨keep .loaded h.loaded,keep .tableEmpty h.tableEmpty,keep .tableFlag h.tableFlag,
    keep .rcu h.rcu,keep .once h.once,keep .count h.count,
    keep .first h.first,keep .second h.second,keep .kernel h.kernel,
    keep .start h.start,keep .size h.size⟩

theorem Field.bounds {a : PAddr} {k : Nat} (h : Field a k) :
    initRoPA.toNat ≤ a.toNat ∧ a.toNat + k ≤ Input.Tail.apPA.toNat := by
  cases h <;> decide +kernel

end KernelFields
end M0.Runtime
