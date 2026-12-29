import M0.Runtime.Metadata.Unused.Code
import M0.Runtime.Metadata.Scan.Geometry
import M0.Runtime.Metadata.Claim.Spec
import M0.Runtime.Metadata.Callee
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Entry conditions for any aligned nonempty interval of tracked frames.
The current descriptor value is needed only by the subsequent LR/SC,
not by the range checks and address calculation proved here. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL M0.Early Allocation Borrow Iris
open FrameMeta (metaSP)
open Scan (Interval)

def sp := metaSP + (-128)
abbrev callee := Callee.slots

abbrev Saved := Callee.Saved sp

def limitBase (q : SegmentKind) := PcRel.upper (alignPCAt q) KA.maxPaddr
def startBase (q : SegmentKind) := PcRel.upper (preparePCAt q) KA.minPaddr
def cursor (a : PAddr) := (a >>> 6) + Setup.metaBase

structure ReadyAt (dst : PAddr) (b : BootConfig) (x : Interval) (s : State) : Prop where
  spAt : s.regs.get 2 = metaSP
  result : s.regs.get 10 = dst
  lo : s.regs.get 11 = x.lo
  hi : s.regs.get 12 = x.hi
  space : Walk.StackSpace s.mem
  published : Track.Published (Track.region b) s.mem
  bounds : Scan.Bounds b x
  nonempty : x.lo < x.hi

structure PostAt (q : SegmentKind) (dst : PAddr) (b : BootConfig) (x : Interval) (s t : State) : Prop where
  saved : Saved s.regs t.mem
  writes : Writes s.mem t.mem (physical (sp+24)) 104
  spAt : t.regs.get 2 = sp
  gp : t.regs.get 3 = s.regs.get 3
  result : t.regs.get 10 = dst
  lo : t.regs.get 11 = x.lo
  hi : t.regs.get 12 = x.hi
  mask : t.regs.get 13 = 4095
  bound : t.regs.get 14 = limitBase q
  start : t.regs.get 15 = startBase q
  metaBase : t.regs.get 9 = Setup.metaBase
  descriptor : t.regs.get 5 = cursor x.lo
  addr : t.regs.get 6 = Slot.va x.lo 5
  sentinel : t.regs.get 17 = -1
  frame : Slot.Frame b x.lo

abbrev Ready := ReadyAt (metaSP+224)
abbrev Post := PostAt .early (metaSP+224)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (x : Interval) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry (Claim.entry .first) sites s (Post b x s)

end M0.Runtime.Metadata.Unused
