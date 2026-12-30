import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Code
import M0.Runtime.Kspace.Table.DirectMap.Check.Setup

/-! The cursor can reside at any readable location. The stack
address is the default for replace_cur_entry's immediate caller.
The specification admits both cursor levels and any PTE contents. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base limit pte : PAddr} {d : Nat}

structure Ready (s : State) (a limit : PAddr) (d : Nat)
    (addr : PAddr := Stack.addr d + 48) (va : PAddr := direct 0) : Prop where
  cursor : s.regs.get 9 = addr
  base : s.regs.get 11 = addr
  object : Cursor.New.Return.Object s.mem a limit d addr va
  aligned : a.toNat % 4096 = 0

structure Post (s t : State) (limit : PAddr) (d : Nat) (pte : PAddr)
    (addr : PAddr := Stack.addr d + 48) (va : PAddr := direct 0)
    (idx : Nat := Check.idx limit) : Prop where
  receiver : t.regs.get 8 = s.regs.get 10
  start : t.regs.get 18 = va
  level : t.regs.get 19 = Cursor.level limit
  guard : t.regs.get 10 = addr + Check.offset limit
  pte : t.regs.get 11 = pte
  slot : t.regs.get 13 = Table.Enter.ord idx
  keeps : ∀ k : BitVec 5, k ∉ [8,10,11,13,14,15,18,19] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a limit : PAddr) (d : Nat) (f : Bytes)
    (addr : PAddr := Stack.addr d + 48) (va : PAddr := direct 0)
    (idx : Nat := Check.idx limit) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t limit d (Table.Enter.selected f idx) addr va idx⌝ ∗
    t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
