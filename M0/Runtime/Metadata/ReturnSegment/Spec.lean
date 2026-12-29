import M0.Runtime.Metadata.ReturnSegment.Code
import M0.Runtime.Metadata.Unused.Spec

/-! Return a successful segment to the iterator. The caller owns
a 24-byte result area and the saved register values on the stack.
The claimed descriptor fields are outside this write footprint. -/
namespace M0.Runtime.Metadata.ReturnSegment
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open FrameMeta (metaSP)
open PadIntegral (Read)
open Scan (Interval)

def resultAddr := metaSP + 224

structure ReadyAt (k : SegmentKind) (dst ra : PAddr) (onePage : Bool) (r : RegMap) (s : State) (x : Interval) : Prop where
  dest : dst = metaSP+224 ∨ dst = metaSP+88
  even : jumpPc ra = ra
  ret : r.get 1 = ra
  ptr : r.get 2 = metaSP
  saved : Unused.Saved r s.mem
  space : Walk.StackSpace s.mem
  sp : s.regs.get 2 = Unused.sp
  result : s.regs.get 10 = dst
  lo : s.regs.get 19 = x.lo
  hi : s.regs.get (if onePage then 12 else 6) = x.hi

structure PostAt (dst : PAddr) (r : RegMap) (s t : State) (x : Interval) : Prop where
  dest : dst = metaSP+224 ∨ dst = metaSP+88
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  gp : t.regs.get 3 = s.regs.get 3
  ok : Read imageBank t.mem dst 1 0
  lo : Read imageBank t.mem (dst+8) 8 x.lo
  hi : Read imageBank t.mem (dst+16) 8 x.hi
  writes : Writes s.mem t.mem (physical dst) 24
  space : Walk.StackSpace t.mem

abbrev Ready := ReadyAt .early resultAddr Scan.returnPC
abbrev Post := PostAt resultAddr

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (k : SegmentKind) (dest ra : PAddr) (onePage : Bool)
    (r : RegMap) (s : State) (x : Interval) : Binary.Contract GF :=
  Segment.contract cpu (entryAt k onePage) ra (sitesAt k onePage) s (fun t => PostAt dest r s t x)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (onePage : Bool) (r : RegMap) (s : State) (x : Interval) :
    Binary.Contract GF :=
  contractAt cpu .early resultAddr Scan.returnPC onePage r s x

end M0.Runtime.Metadata.ReturnSegment
