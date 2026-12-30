import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Code
import M0.Runtime.Kspace.Table.AllocEntry.Install.Count
import M0.Runtime.Metadata.Borrow.Slot.Field

/-! The copied PTE need only have its valid bit clear. The caller
supplies a nonempty replacement and an independent return byte.
The machine-level halfword operation permits arbitrary old counts. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {a record dst pte va pa : PAddr}
    {n : BitVec 16}

structure Ready (b : BootConfig) (s : State) (a record dst pte : PAddr) (n : BitVec 16) : Prop where
  entryPtr : s.regs.get 8 = record
  result : s.regs.get 10 = dst
  present : s.regs.get 11 ≠ 4
  descriptor : s.regs.get 15 = Slot.va a 0
  old : PadIntegral.Read imageBank s.mem (record + 8) 8 pte
  vacant : pte &&& 1 = 0
  frame : Slot.Frame b a
  count : Word s.mem (Slot.pa b a 0) 2 n
  legal : Early.legal dst 1 imageBank = true
  dest : Has s.mem (physical dst) 1
  apart : M0.apart (physical dst) 1 (Slot.pa b a 0) 2

structure Post (b : BootConfig) (s t : State) (a dst : PAddr) (n : BitVec 16) : Prop where
  tag : Word t.mem (physical dst) 1 4
  count : Word t.mem (Slot.pa b a 0) 2 (n+1)
  vacant : t.regs.get 6 &&& 1 = 0
  value : t.regs.get 10 = n.signExtend 64 + 1
  keeps : ∀ k : BitVec 5, k ∉ [6,10,16,17] → t.regs.get k = s.regs.get k
  edits : ∃ m, Writes s.mem m (physical dst) 1 ∧ Writes m t.mem (Slot.pa b a 0) 2

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a dst : PAddr) (n : BitVec 16) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a dst n⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
