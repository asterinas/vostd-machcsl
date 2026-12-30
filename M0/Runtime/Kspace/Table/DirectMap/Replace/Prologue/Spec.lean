import M0.Runtime.Kspace.Table.DirectMap.Replace.Code
import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.Metadata.Spills
import M0.Runtime.Metadata.Scan.Route

/-! Index a 96-byte call frame by its lower offset in the initial
stack. The cursor and argument pointers are arbitrary here. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

structure Room (n : Nat) : Prop where
  aligned : n % 8 = 0
  upper : n + 96 ≤ initStackSize

namespace Prologue

def slots : Saves := Walk.callee.take 6
def base (n : Nat) := physical (Stack.addr n + 48)

def Saved (n : Nat) (r : RegMap) (m : Memory) : Prop :=
  ∀ c ∈ slots, PadIntegral.Read imageBank m (Stack.addr n + c.2.signExtend 64) 8 (r.get c.1)

structure Ready (s : State) (n : Nat) : Prop where
  room : Room n
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr (n+96)

structure Post (s t : State) (n : Nat) : Prop where
  stack : t.regs.get 2 = Stack.addr n
  cursor : t.regs.get 9 = s.regs.get 11
  keeps : ∀ k : BitVec 5, k ∉ [2,9] → t.regs.get k = s.regs.get k
  saved : Saved n s.regs t.mem
  writes : Writes s.mem t.mem (base n) 48
  space : Walk.StackSpace t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (n : Nat) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry Read.entry prologue s (fun t => Post s t n)

end Prologue

end M0.Runtime.Kspace.Table.DirectMap.Replace
