import M0.Runtime.FrameAllocator.Drain.Step.Spec
import M0.Runtime.FrameAllocator.Advance.Before
import M0.Runtime.FrameAllocator.Advance.Chunk
import M0.Runtime.FrameAllocator.Lists.Boot
import M0.Runtime.FrameAllocator.WriteLog.Enter

/-! Loop invariant at each call to the frame allocator. The list model
records all prior insertions. Only jobs not yet submitted still require
unused descriptors. The first call and its successors have identical
preconditions here, including the saved iterator and stack layout. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Chunk
open Schedule (Job)
open Advance (value schedule)
open Lists (Model)
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

def Pages (b : BootConfig) (c : Cursors) (xs : List Job) (m : Memory) :=
  ∀ ⦃x⦄, x ∈ xs → ∀ a : PAddr, (value b c x).lo.toNat ≤ a.toNat → a.toNat < (value b c x).hi.toNat →
    a.toNat % 4096 = 0 → Slot.Frame b a ∧ Slot.Cell b m a

structure Service (img : Image) (m : Memory) : Prop where
  stack : Framed m
  ro : ReadOnly img m
  level : Word m Logger.logPA 1 8
  custom : Word m (Logger.logPA+24) 1 0
  current : Word m (KA.highPA KA.currentCpu) 4 0
  serial : Word m Rust.serialPA 4 2
  count : Has m Feed.counter 8

structure Ready (b : BootConfig) (img : Image) (c : Cursors) (root : RegMap)
    (x : Job) (xs : List Job) (model : Model) (s : State) : Prop where
  step : Step.Ready b img c x root model s
  service : Service img s.mem
  pub : Track.Published (Track.region b) s.mem
  future : Pages b c xs s.mem

/-- Registers, inputs and saved stack slots before calling the logger. -/
structure Caller (b : BootConfig) (c : Cursors) (root : RegMap) (x : Job) (q : State) : Prop where
  input : Inputs (layoutFor b).regions b c.low.tail c.high.tail q.mem
  saved : Take.Saved (Take.called root) q.mem
  sp : root.get 2 = KernelInit.linked.second
  args : Sweep.Args 6 (lower b c.low.tail) (upper b c.high.tail) x q

end M0.Runtime.FrameAllocator.Drain
