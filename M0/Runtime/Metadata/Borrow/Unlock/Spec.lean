import M0.Runtime.Metadata.Borrow.Unlock.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.Metadata.Borrow.Guard.Spec
import M0.Runtime.PadIntegral.Spec

/-! Drop the lock with a byte store. The other three bytes of the
previously acquired word are still zero when the helper is called. -/
namespace M0.Runtime.Metadata.Borrow.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Iris Iris.BI

def lock (table : PAddr) := physical (table + 8)
def result (r : RegMap) (table : PAddr) := ((r.set 8 0).set 18 table).set 1 restoredPC

structure Ready (s : State) (table : PAddr) : Prop where
  ptr : Read imageBank s.mem (s.regs.get 2 + 8) 8 table
  access : legal (table + 8) 1 imageBank = true
  held : Report.Word s.mem (lock table) 4 1

structure Post (s t : State) (table : PAddr) : Prop where
  regs : t.regs = result s.regs table
  mem : t.mem = put (lock table) 1 0 s.mem
  released : Report.Word t.mem (lock table) 4 0
  writes : Writes s.mem t.mem (lock table) 1
  zero : t.regs.get 8 = 0
  ret : t.regs.get 1 = restoredPC
  sp : t.regs.get 2 = s.regs.get 2
  gp : t.regs.get 3 = s.regs.get 3

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (table : PAddr) : Binary.Contract GF :=
  Segment.contract cpu Leaf.done Guard.releasePC sites s (fun t => Post s t table)

end M0.Runtime.Metadata.Borrow.Unlock
