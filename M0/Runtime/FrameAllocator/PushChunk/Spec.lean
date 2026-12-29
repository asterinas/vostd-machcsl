import M0.Runtime.FrameAllocator.PushChunk.Code
import M0.Runtime.FrameAllocator.PushChunk.Start
import M0.Runtime.FrameAllocator.Probe.Spec
import M0.Runtime.FrameAllocator.PushFront.Spec

/-! Insert a chunk into an empty list whose ID has not yet been
allocated. Only the neighbour's membership tag must be known. Other
orders and the running total may already be populated. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat)
    (id total : PAddr) : Prop where
  insert : Insert.Ready s lo k
  published : Track.Published (Track.region b) s.mem
  frame : Slot.Frame b lo
  cell : Slot.Cell b s.mem lo
  tag : Probe.Different b s.mem lo k id
  vacant : Buddy.Vacant s.mem k 0 total
  counter : Word s.mem ListId.counter 8 id
  nonzero : id ≠ 0
  safe : id.toNat < 2^63-1

structure Post (b : BootConfig) (s t : State) (lo : PAddr) (k : Nat)
    (id total : PAddr) : Prop where
  trace : ∃ u v, Start b s u lo k ∧ Probe.Post u v k id (Probe.assigned b lo k) ∧
    PushFront.Post b s.regs v t lo k id total

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat)
    (id total : PAddr) : Binary.Contract GF where
  entry := Insert.entry
  exitPC := Insert.returnPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t lo k id total⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.PushChunk
