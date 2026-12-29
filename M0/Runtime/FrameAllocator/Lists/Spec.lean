import M0.Runtime.FrameAllocator.Lists.Copy
import M0.Runtime.FrameAllocator.PushChunk.More.Code
import M0.Runtime.FrameAllocator.PushChunk.Returned

/-! Insert a free block when its buddy is absent from the order.
All still-unused frames remain available to the next insertion. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open Iris

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) (model : Model) : Prop where
  insert : Insert.Ready s lo k
  published : Track.Published (Track.region b) s.mem
  frame : Slot.Frame b lo
  cell : Slot.Cell b s.mem lo
  lists : Stored b s.mem model
  miss : Buddy.buddyAddr lo k ∉ model.heads k

structure Post (b : BootConfig) (s t : State) (lo : PAddr) (k : Nat) (model : Model) : Prop where
  returned : PushChunk.Returned s t (model.amount+Buddy.size k)
  lists : Stored b t.mem (model.add lo k)
  descriptor : ∀ {a}, Slot.Frame b a → lo ≠ a → Word s.mem (Slot.pa b a 7) 8 0 →
    Copy b s.mem t.mem a

theorem Post.cell {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat} {model : Model}
    (h : Post b s t lo k model) {a} (frame : Slot.Frame b a) (ne : lo ≠ a)
    (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a :=
  Copy.cell (h.descriptor frame ne (old.side 7 (by decide) (by decide) (by decide))) old

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat)
    (model : Model) : Binary.Contract GF where
  entry := Insert.entry
  exitPC := Insert.returnPC
  code := PushChunk.More.rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t lo k model⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Lists
