import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Link
import M0.Runtime.Kspace.Table.Boot.KernelStart.Code
import M0.Runtime.Kspace.Table.Boot.Install.Series.Guards
import M0.Runtime.Kspace.Table.Boot.Install.Series.Frames
import M0.Runtime.Kspace.Table.DirectMap.Drop.Link
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Base

/-! At the executable loop exit, exactly the original level-one guard is occupied. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)
open DirectMap
open Linear Linear.Fill

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u : State} {a word : PAddr} {img : Image} {inv : Cached.Inventory}

abbrev Finished (b : BootConfig) (u t : State) (word : PAddr) (inv : Cached.Inventory) :=
  Install.Series.Result b (batch inv word) u t (batch inv word).steps

theorem dropReady (live : Live img b u.mem a word inv) (out : Finished b u t word inv) :
    Drop.ReadyAt t cursorDepth (leaf inv) guard KA.kernelBase stop := by
  obtain ⟨_,iter⟩ := out.after.iterated
  have last := (batchSize inv word).2.2.1
  refine ⟨cursorRoom,by decide +kernel,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [iter.done last]; exact iter.ready.space
  · rw [iter.done last]; exact iter.ready.stack
  · have active := out.after.active
    rw [ite_eq_right (fun h => h.1 rfl),Install.Series.guardTag] at active
    exact active
  · exact out.frame.ptrAt (i := 0) (by decide) live.object.guard
  · intro i h; exact (Nat.not_lt_zero i h).elim
  · intro i lo hi
    have tag := live.object.tags i hi
    rw [Cursor.New.Pack.Guard.tag,ite_eq_right (Nat.ne_of_gt lo)] at tag
    exact out.frame.tagAt hi (Nat.ne_of_gt lo) tag
  · exact out.frame.beginAt live.object.position
  · exact out.after.fields.stop
  exact out.after.fields.current

def dropCallPC := rv_pc% KA.initKernelTable [463]
def dropReturnPC := rv_pc% KA.initKernelTable [465]
def nextPC := rv_pc% KA.initKernelTable [485]
def unlockRows := ((code KernelStart.call ++ Drop.bodyRows) ++ Release.rows) ++ code KernelStart.checks

theorem callRun (stack : s.regs.get 2 = Stack.addr cursorDepth) :
    Early.run (Loop.finishedPCAt .kernel) s KernelStart.call imageBank = some (Drop.bodyPC,
      Drop.incoming s cursorDepth (PcRel.upper dropCallPC Drop.bodyPC) dropReturnPC) := by
  apply Instruction.link (ops := rv_ops% KernelStart.call) (by kernel_rfl)
  erw [Steps.addi (Drop.base cursorDepth) (by exact congrArg (· + 48) stack),
    PadIntegral.core 1 (PcRel.upper dropCallPC Drop.bodyPC)]
  kernel_rfl

end M0.Runtime.Kspace.Table.Boot.KernelMap
