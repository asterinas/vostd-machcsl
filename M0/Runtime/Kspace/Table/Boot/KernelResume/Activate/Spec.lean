import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Code
import M0.Runtime.Kspace.Table.Boot.KernelResume.Link
import M0.Runtime.Metadata.Borrow.Slot.Link
import M0.Runtime.FrameAllocator.Buddy.Range
import M0.Runtime.Kspace.Pool.Finish.Callback
import MachCSL.WpMappedMemAmo

/-! Claim another reference to the published table. The AMO always
writes first. A previous count at least 2^63-1 diverts to the panic
path before SATP is changed. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)
open FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

def maximum : PAddr := 0x7fffffffffffffff
def endpoint (n : PAddr) := if n < maximum then satpPC else overflowPC
def satp (a : PAddr) := PagingMode.sv48.satp (Tree.ppn a)

structure Ready (b : BootConfig) (t : State) (a n : PAddr) : Prop where
  frame : Slot.Frame b a
  root : t.regs.get 10 = Slot.va a 0
  inc : t.regs.get 11 = 1
  ref : t.regs.get 12 = Slot.va a 5
  count : Word t.mem (Slot.pa b a 5) 8 n

structure Prepared (b : BootConfig) (t u : State) (a n : PAddr) : Prop where
  writes : Writes t.mem u.mem (Slot.pa b a 5) 8
  count : Word u.mem (Slot.pa b a 5) 8 (n+1)
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12,13] → u.regs.get k = t.regs.get k
  normal : n < maximum → u.regs.get 10 = satp a ∧ u.regs.get 11 = 0
  overflow : ¬ n < maximum → u.regs.get 10 = Slot.va a 0 ∧ u.regs.get 12 = n

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (t : State) (a n : PAddr) : Binary.Contract GF where
  entry := refPC
  exitPC := endpoint n
  code := rows
  pre := t.own cpu
  post := iprop% ∃ u : State, ⌜Prepared b t u a n⌝ ∗ u.own cpu


end M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
