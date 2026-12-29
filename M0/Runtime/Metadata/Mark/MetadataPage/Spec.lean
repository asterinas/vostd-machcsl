import M0.Runtime.Metadata.Mark.MetadataPage.Code
import M0.Runtime.Metadata.Mark.Stock

/-! A successful call marks the descriptor pages themselves. All
earlier claims survive. The result is ready for the metadata caller's
success check and its final loads of the physical interval. -/
namespace M0.Runtime.Metadata.Mark.MetadataPage
open MachCSL M0.Early Allocation Borrow Pools Iris
open FrameMeta (metaSP)

abbrev resultAddr := metaSP + 88

def args (b : BootConfig) (s : State) : State :=
  ⟨(s.regs.set 11 (Scan.metadata b).lo).set 12 (Scan.metadata b).hi,s.mem⟩

def called (b : BootConfig) (s : State) :=
  SegmentCall.invoked resultAddr exitPC (args b s)

structure Post (b : BootConfig) (c : Cursors) (done : List Kind) (s t : State) : Prop where
  stock : Stock b c (.descriptors :: done) t.mem
  sp : t.regs.get 2 = metaSP
  trace : Construct.PostAt .metaPage resultAddr b (Scan.metadata b) (called b s) t

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (done : List Kind) (s : State) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b c done s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Mark.MetadataPage
