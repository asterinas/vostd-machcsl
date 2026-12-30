import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Code
import M0.Runtime.Kspace.Table.DirectMap.Check.Setup

/-! The cursor can reside at any readable location. The stack
address is the default for replace_cur_entry's immediate caller.
The specification admits every leaf level and any PTE contents. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base pte va : PAddr} {l : Page} {i : Nat}

structure Ready (s : State) (a : PAddr) (l : Page) (base va : PAddr) : Prop where
  cursor : s.regs.get 9 = base
  ref : s.regs.get 11 = base
  level : PadIntegral.Read imageBank s.mem (base + 104) 1 l.level
  guard : Check.Fields s.mem a base l va
  aligned : a.toNat % 4096 = 0

structure Post (s t : State) (l : Page) (pte base va : PAddr) (idx : Nat) : Prop where
  receiver : t.regs.get 8 = s.regs.get 10
  start : t.regs.get 18 = va
  level : t.regs.get 19 = l.tag
  guard : t.regs.get 10 = base + Check.slotOffset l
  pte : t.regs.get 11 = pte
  slot : t.regs.get 13 = Table.Enter.ord idx
  keeps : ∀ k : BitVec 5, k ∉ [8,10,11,13,14,15,18,19] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (l : Page) (f : Bytes)
    (base va : PAddr) (idx : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t l (Table.Enter.selected f idx) base va idx⌝ ∗
    t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
