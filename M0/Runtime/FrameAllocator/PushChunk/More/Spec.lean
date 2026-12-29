import M0.Runtime.FrameAllocator.PushChunk.More.Code
import M0.Runtime.FrameAllocator.PushChunk.Spec
import M0.Runtime.FrameAllocator.PushFront.More.Spec
import M0.Runtime.FrameAllocator.Probe.Existing.Spec

/-! Insert into a nonempty order without coalescing. Only the old head
is dereferenced. Its predecessor field must still be empty. -/
namespace M0.Runtime.FrameAllocator.PushChunk.More
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open PushFront.More (Occupied)

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat)
    (prev id len total tail : PAddr) : Prop where
  insert : Insert.Ready s lo k
  published : Track.Published (Track.region b) s.mem
  frame : Slot.Frame b lo
  cell : Slot.Cell b s.mem lo
  tag : Probe.Different b s.mem lo k id
  prior : Slot.Frame b prev
  diff : lo ≠ prev
  list : Occupied b s.mem k prev id len total tail
  nonzero : id ≠ 0

structure Post (b : BootConfig) (s t : State) (lo : PAddr) (k : Nat)
    (prev id len total tail : PAddr) : Prop where
  trace : ∃ u v, Start b s u lo k ∧ Probe.Existing.Post u v ∧
    PushFront.More.Post b s.regs v t lo k prev id len total tail

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (lo : PAddr)
    (k : Nat) (prev id len total tail : PAddr) : Binary.Contract GF where
  entry := Insert.entry
  exitPC := Insert.returnPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t lo k prev id len total tail⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.PushChunk.More
