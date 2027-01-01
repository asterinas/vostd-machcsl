import M0.Runtime.Kspace.Table.Cursor.Dfs.Restored

/-! A zero-filled subtree has no live descendants. The leaf case
has no index arithmetic and makes no page-table load. Both calls
write only their own DFS stack frame. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Clear
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat} {l : BitVec 8}

def rows := Start.rows ++ Empty.rows

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (l : BitVec 8) :
    Prop extends input : Start.InputFrame b s a d l where
  range : l = 1 ∨ ∃ r : Start.Slice, r.depth.level = l ∧ s.regs.get 13 = r.base ∧
    s.regs.get 14 = r.low ∧ s.regs.get 15 = r.high ∧ r.Valid

theorem ofRange {r : Start.Slice} (h : Start.Ready b s a d r) : Ready b s a d r.depth.level :=
  ⟨h.input,.inr ⟨r,rfl,h.base,h.low,h.high,h.valid⟩⟩

structure Post (s t : State) (d : Nat) : Prop where
  restored : Restored s t d
  writes : Writes s.mem t.mem (physical (Start.sp d)) 128

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) : Binary.Contract GF where
  entry := Start.entry
  exitPC := Empty.exitPC s
  code := rows
  pre := iprop% s.own cpu ∗ block a 4096 (fun _ => 0)
  post := iprop% ∃ t : State, ⌜Post s t d⌝ ∗ t.own cpu ∗ block a 4096 (fun _ => 0)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Clear
