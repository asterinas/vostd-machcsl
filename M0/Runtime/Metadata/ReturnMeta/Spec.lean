import M0.Runtime.Metadata.ReturnMeta.Code
import M0.Runtime.Metadata.Caller
import M0.Runtime.Metadata.Scan.Model
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! The descriptor constructor returns into the caller's frame at +88.
Reload its two endpoints, restore the saved register file and return
to the caller at the address originally spilled by frame::meta::init. -/
namespace M0.Runtime.Metadata.ReturnMeta
open MachCSL M0.Early Allocation Borrow Iris
open FrameMeta (metaSP)
open Scan (Interval)
open PadIntegral (Read)

structure Ready (r : RegMap) (s : State) (x : Interval) : Prop where
  saved : Caller.Saved r s.mem
  sp : s.regs.get 2 = metaSP
  ok : Read imageBank s.mem (metaSP+88) 1 0
  lo : Read imageBank s.mem (metaSP+96) 8 x.lo
  hi : Read imageBank s.mem (metaSP+104) 8 x.hi

structure Post (r : RegMap) (s t : State) (x : Interval) : Prop where
  mem : t.mem = s.mem
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  gp : t.regs.get 3 = s.regs.get 3
  lo : t.regs.get 10 = x.lo
  hi : t.regs.get 11 = x.hi

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) (x : Interval) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post r s t x)

end M0.Runtime.Metadata.ReturnMeta
