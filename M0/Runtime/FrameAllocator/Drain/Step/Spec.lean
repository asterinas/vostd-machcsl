import M0.Runtime.FrameAllocator.ReturnAdd.Link
import M0.Runtime.FrameAllocator.Chunk.Sequence.Link
import M0.Runtime.FrameAllocator.Advance.Gap
import M0.Runtime.FrameAllocator.Advance.Held

/-! Complete one scheduled submission, publish the new total, release
the lock and either load the next job's arguments or return to Rust. -/
namespace M0.Runtime.FrameAllocator.Drain.Step
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools M0.Regions.Normalize
open Chunk
open Schedule (Job)
open Advance (value)
open Lists (Model)

def caller (b : BootConfig) (c : Cursors) (x : Job) (root : RegMap) :=
  Advance.Held (layoutFor b).regions b c.low.tail c.high.tail x root

def bytes (b : BootConfig) (c : Cursors) (x : Job) :=
  (value b c x).hi - (value b c x).lo

def rows := (Sequence.rows ++ ReturnAdd.rows) ++ Advance.rows

structure Ready (b : BootConfig) (img : Image) (c : Cursors) (x : Job) (root : RegMap)
    (model : Model) (s : State) : Prop where
  start : ∃ callback z, Invoked z s true (value b c x).lo (bytes b c x) ∧
    caller b c x root callback s.mem ∧
    Sequence.Ready b img callback (value b c x).lo (bytes b c x) (value b c x).hi model s.mem

structure Post (b : BootConfig) (c : Cursors) (x : Job) (xs : List Job)
    (root : RegMap) (model : Model) (s t : State) : Prop where
  trace : ∃ callback u v, caller b c x root callback s.mem ∧
    Sequence.Post b callback (value b c x).lo (bytes b c x) (value b c x).hi model s u ∧
    ReturnAdd.Post callback u v (model.amount + bytes b c x) ∧
    Advance.Post 6 (lower b c.low.tail) (upper b c.high.tail) xs.head? root v t

end M0.Runtime.FrameAllocator.Drain.Step
