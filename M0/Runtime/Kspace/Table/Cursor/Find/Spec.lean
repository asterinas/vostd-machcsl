import M0.Runtime.Kspace.Table.Cursor.Find.Code
import M0.Runtime.Kspace.Table.Cursor.Bounds
import M0.Runtime.Kspace.Table.Enter.Lookup

/-! The cursor's decision is determined by the mapping endpoints and
the selected kernel pointer. The returned table is still owned by the
caller on both paths. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

def chosen (root limit child : PAddr) := if wide limit then root else child

structure Ready (s : State) (root limit : PAddr) : Prop where
  range : Range limit
  top : s.regs.get 20 = 4
  order : s.regs.get 21 = level limit
  start : s.regs.get 19 = direct 0
  last : s.regs.get 24 = direct limit + (-1)
  base : s.regs.get 26 = direct 0
  mask : s.regs.get 23 = Setup.ppnMask
  table : s.regs.get 9 = root
  empty : s.regs.get 10 = 0

structure Lookup (bank : RamBank) (root first : PAddr) (f : Bytes) (i : Nat := 256) : Prop where
  mapped : Memset.Region bank root 4096
  valid : Enter.selected f i &&& 1 = 1
  nonleaf : Enter.selected f i &&& 14 = 0
  decoded : ((Enter.selected f i) <<< 2) &&& Setup.ppnMask = first

structure Post (s t : State) (root limit first : PAddr) : Prop where
  table : t.regs.get 9 = chosen root limit first
  keeps : ∀ k : BitVec 5, k ∉ [9,10,11,12,13,18,27] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (root limit first : PAddr) (f : Bytes) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block root 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t root limit first⌝ ∗ t.own cpu ∗ block root 4096 f

end M0.Runtime.Kspace.Table.Cursor.Find
