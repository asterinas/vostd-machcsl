import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Spec

/-! The DFS epilogue releases the descriptor selected in s0.
The return PC and saved register values come from the caller. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Finish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s u t : State} {a : PAddr} {d : Nat}

structure Ready (b : BootConfig) (s u : State) (a : PAddr) (d : Nat) : Prop where
  unlock : Unlock.Ready b u a .cursor
  layout : Callee.Frame.Layout Enter.bytes (Enter.sp d)
  saved : Callee.Frame.Saved Enter.bytes (Enter.sp d) s.regs u.mem
  ptr : u.regs.get 2 = Enter.sp d
  origin : Enter.sp d + Enter.bytes.signExtend 64 = s.regs.get 2
  gp : u.regs.get 3 = s.regs.get 3
  tp : u.regs.get 4 = s.regs.get 4

structure Post (b : BootConfig) (s u t : State) (a : PAddr) : Prop
    extends Cursor.Dfs.Empty.Restored s t where
  unlocked : Report.Word t.mem (Unlock.flag b a) 1 0
  writes : Writes u.mem t.mem (Unlock.flag b a) 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s u : State) (a : PAddr) : Binary.Contract GF where
  entry := finishPC
  exitPC := jumpPc (s.regs.get 1)
  code := tail
  pre := u.own cpu
  post := iprop% ∃ t : State, ⌜Post b s u t a⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Release.Finish
