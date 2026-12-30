import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec
import M0.Runtime.Metadata.Callee.Pop

/-! Traversal of a zeroed table resumes its caller without another
store. State s is at function entry and u follows the DFS prologue. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}


def exitPC (s : State) := jumpPc (s.regs.get 1)

structure Restored (s t : State) : Prop where
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = s.regs.get k
  gp : t.regs.get 3 = s.regs.get 3
  tp : t.regs.get 4 = s.regs.get 4

structure Post (s u t : State) : Prop extends Restored s t where
  mem : t.mem = u.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s u : State) (a : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC s
  code := rows
  pre := iprop(u.own cpu ∗ block a 4096 (fun _ => 0))
  post := iprop% ∃ t : State, ⌜Post s u t⌝ ∗ t.own cpu ∗ block a 4096 (fun _ => 0)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
