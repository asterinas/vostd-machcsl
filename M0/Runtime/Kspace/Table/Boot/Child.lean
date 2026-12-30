import M0.Runtime.Kspace.Table.Boot.Root
import M0.Runtime.Kspace.Table.AllocEntry.Link

/-! Place the 96-byte child allocator frame below the root constructor. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Iris.BI Iris.ProofMode

def depth := (physical Next.tableSP).toNat - initStackPA.toNat - 96

theorem stack : Next.tableSP = AllocEntry.top depth := by kernel_rfl
theorem room : AllocEntry.Room depth := by constructor <;> decide +kernel

end M0.Runtime.Kspace.Table.Boot
