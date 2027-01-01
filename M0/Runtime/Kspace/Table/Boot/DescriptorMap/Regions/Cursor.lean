import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Link
import M0.Runtime.Kspace.Table.DirectMap.Next.Link

/-! Read the selected physical extent and the runtime load offset.
The third Cursor::new request maps the page-rounded kernel image. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open DirectMap.Next (forward mask covered order)
variable {d : Nat} {pa len offset bytes : PAddr}

structure KernelRow (m : Memory) (i : Nat) (pa len offset : PAddr) : Prop where
  start : Read imageBank m (Mark.cursor i) 8 pa
  size : Read imageBank m (Mark.cursor i + 8) 8 len
  loaded : Read imageBank m KA.loadedOffset 8 offset

structure Request (s : State) (d i : Nat) (pa len offset : PAddr) : Prop where
  room : Cursor.Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  tag : s.regs.get 10 = ptr i
  row : KernelRow s.mem i pa len offset

structure Called (s t : State) (d : Nat) (pa len offset : PAddr) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  result : t.regs.get 10 = Stack.addr d + 208
  table : t.regs.get 11 = Stack.addr d
  token : t.regs.get 12 = Stack.addr d + 327
  source : t.regs.get 13 = location
  interval : t.regs.get 14 = Stack.addr d + 32
  level : t.regs.get 15 = order (covered (offset + pa) len)
  ra : t.regs.get 1 = returnPC
  physical : t.regs.get 9 = pa
  beginAt : t.regs.get 18 = offset + pa
  size : t.regs.get 19 = covered (offset + pa) len
  first : Word t.mem (Cursor.lo d) 8 (offset + pa)
  last : Word t.mem (Cursor.hi d) 8 (offset + pa + len)
  keeps : ∀ k : BitVec 5, k ∉ [1,9,10,11,12,13,14,15,18,19] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (Cursor.lo d) 16

def cursorContract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (pa len offset : PAddr) : Binary.Contract GF :=
  Segment.contract cpu foundPC exitPC cursorSites s (fun t => Called s t d pa len offset)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
