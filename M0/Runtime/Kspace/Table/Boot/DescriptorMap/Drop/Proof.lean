import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Spec

/-! Pass the cursor address and set the link for dfs_release_lock. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Linear Linear.Fill

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t : State} {b : BootConfig} {child : PAddr}

theorem callRun (stack : s.regs.get 2 = Stack.addr cursorDepth) :
    Early.run entry s call imageBank = some (DirectMap.Drop.bodyPC,
      DirectMap.Drop.incoming s cursorDepth (PcRel.upper callPC DirectMap.Drop.bodyPC) returnPC) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [Steps.addi (DirectMap.Drop.base cursorDepth) (by exact congrArg (· + 48) stack),
    PadIntegral.core 1 (PcRel.upper callPC DirectMap.Drop.bodyPC)]
  kernel_rfl

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
