import M0.Runtime.Kspace.Table.Boot.KernelOnce.Code
import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.Metadata.Callee.Epilogue
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Metadata.Steps
import M0.Runtime.AtomicAccess
import M0.Boot.PostFdt.CompareExchange

/-! The uncontended spin::Once call saves five registers, takes a zero
word with LR/SC, stores the supplied pointer and publishes a ready byte.
The table need not be active. This contract transfers the pointer as data
and makes no assertion about its target. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

def slots : Saves := (Callee.Frame.slots 64).take 5
def frame (d : Nat) := Stack.addr (d-64)
def bottom (d : Nat) := Slots.first (d-64) 24

structure Room (d : Nat) : Prop where
  lower : 64 ≤ d
  align : d % 8 = 0
  upper : d ≤ initStackSize

/-- Both addresses belong to the high kernel window and the four-byte
atomic word is disjoint from the pointer and the stack. -/
structure Location (va pa : PAddr) : Prop where
  data : legal va 8 imageBank = true
  flag : legal (va+8) 1 imageBank = true
  translated : physical va = pa
  status : physical (va+8) = pa+8
  high : 0xffffffff80200000 ≤ (va+8).toNat ∧ (va+8).toNat < 0xffffffff80400000 ∧
    phys (va+8) = pa+8
  valid : kernelWindow.contains (pa+8) 4
  av : (va+8).toNat % 4 = 0
  ap : (pa+8).toNat % 4 = 0
  above : initStackPA.toNat + initStackSize ≤ pa.toNat
  offset : (pa+8).toNat = pa.toNat + 8

structure Ready (s : State) (d : Nat) (va pa value ra : PAddr) : Prop where
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  cells : Location va pa
  arg : s.regs.get 10 = va
  payload : s.regs.get 11 = value
  caller : jumpPc (s.regs.get 1) = ra
  slot : Has s.mem pa 8
  zero : Word s.mem (pa+8) 4 0

/-- Only the saved registers, the payload and the word used by LR/SC
are touched. The byte store after the fence is the last update. -/
structure Published (m n : Memory) (d : Nat) (pa value : PAddr) : Prop where
  data : Word n pa 8 value
  flag : Word n (pa+8) 1 2
  writes : ∃ t, Writes m t (bottom d) 40 ∧ Writes t n pa 12

structure Post (s t : State) (d : Nat) (pa value : PAddr) : Prop extends
    Published s.mem t.mem d pa value where
  restored : ∀ k ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27],
    t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (pa value ra : PAddr) : Binary.Contract GF where
  entry := KA.kernelTableSlow
  exitPC := ra
  code := slowRows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d pa value⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Boot.KernelOnce
