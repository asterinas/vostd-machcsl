import M0.Runtime.Metadata.Borrow.Capture.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.Metadata.Borrow.Spec
import M0.Runtime.PadIntegral.Spec

/-! Two live pointers provide the loop bound. Only the slot at SP+48 is
written, even if the count is zero. The nonempty case enters setup. -/
namespace M0.Runtime.Metadata.Borrow.Capture
open MachCSL M0.Early Allocation
open PadIntegral (Read)
open Iris

structure Ready (s : State) (p n : PAddr) : Prop where
  head : Read imageBank s.mem (s.regs.get 8) 8 p
  count : Read imageBank s.mem p 8 n
  legal : Early.legal (s.regs.get 2 + 48) 8 imageBank = true
  slot : Has s.mem (physical (s.regs.get 2 + 48)) 8

structure Post (s t : State) (n : PAddr) : Prop where
  regs : t.regs = (s.regs.set 10 n)
  mem : t.mem = put (physical (s.regs.get 2 + 48)) 8 n s.mem
  saved : Read imageBank t.mem (t.regs.get 2 + 48) 8 n
  writes : Writes s.mem t.mem (physical (s.regs.get 2 + 48)) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (n : PAddr) : Binary.Contract GF :=
  Segment.contract cpu Publish.exitPC setupPC sites s (fun t => Post s t n)

end M0.Runtime.Metadata.Borrow.Capture
