import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Code
import M0.Runtime.Kspace.Table.Cursor.Child.Request
import M0.Runtime.Kspace.Table.Unlock.Link

/-! At a successful alloc_entry return, both descriptors are locked.
Only the parent lock byte is written on the way back to the loop. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a child word old limit source lo hi : PAddr}
    {d i : Nat} {l : BitVec 8} {rank : PAddr}

structure Ready (b : BootConfig) (s : State) (a child rank : PAddr) (d : Nat) : Prop where
  stack : s.regs.get 2 = New.sp d
  tag : s.regs.get 10 = 1
  value : s.regs.get 11 = Slot.va child 0
  current : s.regs.get 20 = rank
  low : rank = 1 ∨ rank = 2
  saved : PadIntegral.Read imageBank s.mem (refPtr d) 8 (Slot.va a 0)
  bias : PadIntegral.Read imageBank s.mem (New.sp d + 24) 8 New.descriptorBias
  parent : Slot.Frame b a
  aligned : child.toNat % 4096 = 0
  byte : Has s.mem (Unlock.flag b a) 1

structure Post (b : BootConfig) (s t : State) (a child : PAddr) : Prop where
  tag : t.regs.get 10 = 1
  page : t.regs.get 9 = child
  guard : t.regs.get 22 = Slot.va child 0
  kept : ∀ k : BitVec 5, k ∉ [9,10,12,13,22] → t.regs.get k = s.regs.get k
  unlocked : Word t.mem (Unlock.flag b a) 1 0
  edit : Writes s.mem t.mem (Unlock.flag b a) 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a child : PAddr) : Binary.Contract GF where
  entry := afterPC
  exitPC := Find.entry
  code := releaseRows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a child⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
