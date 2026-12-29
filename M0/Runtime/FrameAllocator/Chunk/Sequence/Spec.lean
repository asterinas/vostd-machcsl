import M0.Runtime.FrameAllocator.Chunk.Prefix
import M0.Runtime.FrameAllocator.Chunk.Resume
import M0.Runtime.FrameAllocator.Lists.Spec

/-! A whole maximal-block loop. The caller supplies the valid range,
unused descriptors for the remaining pages and a representation of
the existing intrusive lists. No ascending-order condition is needed. -/
namespace M0.Runtime.FrameAllocator.Chunk.Sequence
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Buddy (order)
open Lists (Model)
open Iris

def body := PushChunk.More.rows ++ code resume
def rows := body ++ revisit

structure Ready (b : BootConfig) (img : Image) (r : RegMap) (lo bytes stop : PAddr)
    (model : Model) (m : Memory) : Prop where
  finish : lo.toNat + bytes.toNat = stop.toNat
  saved : Saved r m
  ro : ReadOnly img m
  published : Track.Published (Track.region b) m
  pages : ∀ a : PAddr, lo.toNat ≤ a.toNat → a.toNat < stop.toNat → a.toNat % 4096 = 0 →
    Slot.Frame b a ∧ Slot.Cell b m a
  lists : Lists.Stored b m model
  prior : Prefix model lo stop

inductive Trace (b : BootConfig) :
    PAddr → PAddr → Model → Model → Memory → Memory → Prop
  | last {lo bytes : PAddr} {s t : State} {model : Model}
      (range : Buddy.Range lo bytes)
      (push : Lists.Post b s t lo (order lo bytes) model)
      (done : rest lo bytes = 0) :
      Trace b lo bytes model (model.add lo (order lo bytes)) s.mem t.mem
  | step {lo bytes : PAddr} {s t : State} {m : Memory} {model final : Model}
      (range : Buddy.Range lo bytes)
      (push : Lists.Post b s t lo (order lo bytes) model)
      (more : rest lo bytes ≠ 0)
      (tail : Trace b (following lo bytes) (rest lo bytes) (model.add lo (order lo bytes))
        final t.mem m) : Trace b lo bytes model final s.mem m

structure Post (b : BootConfig) (r : RegMap) (lo bytes stop : PAddr)
    (model : Model) (s t : State) : Prop where
  ready : ReturnAdd.Ready r t (model.amount+bytes)
  trace : ∃ final, Trace b lo bytes model final s.mem t.mem ∧ Lists.Stored b t.mem final ∧
    Prefix final stop stop ∧ final.amount = model.amount + bytes

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (r : RegMap) (lo bytes stop : PAddr)
    (model : Model) (s : State) : Binary.Contract GF where
  entry := Insert.entry
  exitPC := ReturnAdd.entry
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b r lo bytes stop model s t⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Chunk.Sequence
