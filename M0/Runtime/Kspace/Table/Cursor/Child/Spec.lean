import M0.Runtime.Kspace.Table.Cursor.Child.Code
import M0.Runtime.Kspace.Table.Cursor.Find.Link

/-! A level-three table covers 512 entries of 1 GiB. Decisions use
the last included byte, even when the exclusive end is aligned. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open Iris

def slot (v : PAddr) := v.toNat / 2^30 % 512

def descend (stop : Bool) (lo hi : PAddr) : Bool :=
  !stop && decide (slot lo = slot (hi + (-1)))

def target (down : Bool) := if down then takePC else Lock.entry

structure Ready (s : State) (a lo hi : PAddr) : Prop where
  pointer : s.regs.get 9 = a
  start : s.regs.get 19 = lo
  last : s.regs.get 24 = hi + (-1)
  top : s.regs.get 20 = 4
  level : s.regs.get 27 = 3
  base : s.regs.get 26 = direct 0

structure Probed (s t : State) (lo : PAddr) (down : Bool) : Prop where
  kept : ∀ k : BitVec 5, k ∉ [10,11,12,13,18,20,27] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem
  missing : down = true → t.regs.get 18 = BitVec.ofNat 64 (slot lo) ∧ t.regs.get 27 = 2

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a lo hi : PAddr) (stop : Bool) : Binary.Contract GF where
  entry := Find.nextPC stop
  exitPC := target (descend stop lo hi)
  code := probeRows
  pre := iprop(s.own cpu ∗ block a 4096 (fun _ => 0))
  post := iprop% ∃ t : State, ⌜Probed s t lo (descend stop lo hi)⌝ ∗
    t.own cpu ∗ block a 4096 (fun _ => 0)


end M0.Runtime.Kspace.Table.Cursor.Child
