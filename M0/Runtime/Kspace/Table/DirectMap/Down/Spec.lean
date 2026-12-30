import M0.Runtime.Kspace.Table.DirectMap.Down.Code
import M0.Runtime.Kspace.Table.DirectMap.Check.Setup
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Resolve the descriptor and PTE address for a request below the
locked cursor level. The actual load belongs to the next contract. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Down
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)
open Cursor.Dfs.Start (ppnMask)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

structure Ready (s : State) (a : PAddr) (d : Nat) (limit va : PAddr) (i : Nat) : Prop where
  cursor : s.regs.get 8 = Stack.addr d + 48
  current : s.regs.get 11 = Cursor.level limit
  request : s.regs.get 21 ≤ Cursor.level limit
  bias : s.regs.get 22 = Clear.delta
  object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) va
  aligned : a.toNat % 4096 = 0
  index : Check.shiftedAt limit va &&& 511 = Table.Enter.ord i
  bound : i < 512

structure Post (s t : State) (a : PAddr) (d : Nat) (limit : PAddr) (i : Nat) : Prop where
  descriptor : t.regs.get 10 = Slot.va a 0
  address : t.regs.get 12 = wordAt (direct a) i
  guard : t.regs.get 13 = Check.guardVA limit d
  table : t.regs.get 14 = direct a
  index : t.regs.get 15 = Table.Enter.ord i
  token : t.regs.get 18 = Stack.addr d + 327
  location : t.regs.get 19 = Cursor.location
  bound : i < 512
  levelMax : t.regs.get 23 = 3
  one : t.regs.get 24 = 1
  mask : t.regs.get 25 = ppnMask
  metaPtr : t.regs.get 26 = Borrow.Setup.metaBase
  keeps : ∀ k : BitVec 5, k ∉ [10,12,13,14,15,18,19,23,24,25,26] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (limit : PAddr) (i : Nat) :
    Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post s t a d limit i)

end M0.Runtime.Kspace.Table.DirectMap.Down
