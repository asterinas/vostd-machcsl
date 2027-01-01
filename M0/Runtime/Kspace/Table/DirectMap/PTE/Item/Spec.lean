import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Code
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Frame
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Preserve

/-! Repack the mapping item after the vacant-entry update. The
address of the cursor frame, page level and untouched registers
are independent of the caller that reached the increment. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)

open Setup (sp)

structure Ready (s : State) (d : Nat) (l : Page) (pa : PAddr := 0) (exec : Bool := false) : Prop where
  layout : Setup.Layout d
  stack : s.regs.get 2 = sp d
  item : s.regs.get 12 = Stack.addr d + 208
  present : s.regs.get 11 = 1
  tag : s.regs.get 13 = 1
  kind : s.regs.get 14 = 1
  space : Walk.StackSpace s.mem
  request : Enter.RequestFor s.mem d l pa exec

structure Fields (m : Memory) (d : Nat) (pa : PAddr := 0) (exec : Bool := false) : Prop where
  tag : Read imageBank m (sp d + 8) 1 2
  low : Read imageBank m (sp d + 9) 1 4
  high : Read imageBank m (sp d + 10) 1 (PageEntry.perms exec)
  kind : Read imageBank m (sp d + 11) 1 2
  page : Read imageBank m (sp d + 16) 8 pa

structure Post (s t : State) (d : Nat) (l : Page) (pa : PAddr := 0) (exec : Bool := false) : Prop where
  stack : t.regs.get 2 = sp d
  arg : t.regs.get 10 = sp d + 8
  level : t.regs.get 11 = l.tag
  ra : t.regs.get 1 = returnPC
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,14,15] → t.regs.get k = s.regs.get k
  fields : Fields t.mem d pa exec
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (physical (sp d + 8)) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (l : Page) (pa : PAddr := 0) (exec : Bool := false) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post s t d l pa exec)

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
