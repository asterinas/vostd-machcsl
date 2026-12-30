import M0.Runtime.Kspace.Table.DirectMap.Replace.Prologue.Spec

/-! Construct an Entry from the selected lock, old PTE and index.
The mapping item is already in x12. Its address is preserved. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Pass
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

structure Ready (s : State) (n : Nat) (guard pte idx : PAddr) : Prop where
  room : Room n
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr n
  guard : s.regs.get 10 = guard
  pte : s.regs.get 11 = pte
  slot : s.regs.get 13 = idx

def base (n : Nat) := physical (Stack.addr n + 24)

structure Record (m : Memory) (n : Nat) (guard pte idx : PAddr) : Prop where
  guard : PadIntegral.Read imageBank m (Stack.addr n + 24) 8 (guard + 8)
  pte : PadIntegral.Read imageBank m (Stack.addr n + 32) 8 pte
  slot : PadIntegral.Read imageBank m (Stack.addr n + 40) 8 idx

structure Post (s t : State) (n : Nat) (guard pte idx : PAddr) : Prop where
  ra : t.regs.get 1 = returnPC
  result : t.regs.get 10 = Stack.addr n + 8
  entryPtr : t.regs.get 11 = Stack.addr n + 24
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11] → t.regs.get k = s.regs.get k
  record : Record t.mem n guard pte idx
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (base n) 24

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (n : Nat) (guard pte idx : PAddr) : Binary.Contract GF :=
  Borrow.Segment.contract cpu fieldPC exitPC pass s (fun t => Post s t n guard pte idx)

end M0.Runtime.Kspace.Table.DirectMap.Replace.Pass
