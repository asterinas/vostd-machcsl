import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Spec

/-! The iteration state has no dependence on the contents of the
slot or on which recursive subtree, if any, has just returned. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Step
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}

def lower (r : Slice) (i : Nat) := BitVec.ofNat 64 i * r.depth.word + r.base

def exitPC (r : Slice) (i : Nat) := if i + 1 = r.stop then Start.returnPC else Read.entry

structure Point (s : State) (a : PAddr) (r : Slice) (i : Nat) : Prop where
  ptr : s.regs.get 23 = wordAt (direct a) i
  left : s.regs.get 25 = BitVec.ofNat 64 (512 - i)
  count : s.regs.get 26 = BitVec.ofNat 64 (r.stop - i)
  stride : s.regs.get 22 = r.depth.word
  current : s.regs.get 20 = lower r i
  following : s.regs.get 24 = lower r (i+1)

structure Ready (s : State) (a : PAddr) (r : Slice) (i : Nat) : Prop extends Point s a r i where
  more : i < r.stop
  limit : r.stop ≤ 512

structure Post (s t : State) (a : PAddr) (r : Slice) (i : Nat) : Prop
    extends Point t a r (i+1) where
  keeps : ∀ k : BitVec 5, k ∉ [20,23,24,25,26] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (r : Slice) (i : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC r i
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a r i⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor.Dfs.Step
