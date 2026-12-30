import M0.Runtime.FrameAllocator.Drain.Final

/-! Observable consequences at the return from frame allocator setup.
Both totals describe the exact number of bytes in the concrete lists,
including repeated orders. Account for the caller's saved registers
and identify the tracked frames covered by those lists. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Chunk
open Schedule (Job)
open Advance (value schedule)
open Lists (Model)
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

open Lists (Block)

def finalModel (b : BootConfig) (c : Cursors) := finish b c (schedule b c) .initial
def availableBytes (b : BootConfig) (c : Cursors) := size b c (schedule b c)

/-- The initial free lists persist while the refill caller takes the
global lock. A completed drain always publishes with the lock clear. -/
structure Published (b : BootConfig) (c : Cursors) (m : Memory) (lock : BitVec 32 := 0) : Prop where
  descriptors : Final b c m
  stored : Lists.Stored b m (finalModel b c)
  total : Word m buddySizePA 8 (BitVec.ofNat 64 (availableBytes b c))
  count : Word m ReturnAdd.totalPA 8 (BitVec.ofNat 64 (availableBytes b c))
  exactSize : (BitVec.ofNat 64 (availableBytes b c)).toNat = availableBytes b c
  sum : ((blocks b c (schedule b c)).map (fun x => Buddy.chunkBytes x.order)).sum = availableBytes b c
  lockWord : Word m buddyLockPA 4 lock
  covers : ∀ ⦃a⦄, Slot.Frame b a → (Mark.Unclaimed b c a ↔ ∃ x : Block,
    x.addr ∈ (finalModel b c).heads x.order ∧ x.contains a.toNat)
  unique : ∀ ⦃x y : Block⦄ ⦃pos⦄,
    x.addr ∈ (finalModel b c).heads x.order → y.addr ∈ (finalModel b c).heads y.order →
    x.contains pos → y.contains pos → x = y
  distinct : ((blocks b c (schedule b c)).map Block.addr).Nodup

structure Result (b : BootConfig) (c : Cursors) (r : RegMap) (t : State) : Prop
    extends Published b c t.mem where
  returned : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27],
    t.regs.get k = (Take.called r).get k

variable {b : BootConfig} {img : Image} {r : RegMap} {c : Cursors} {pool : FreeRAM}
    {s t u v q a : State} {m : Memory} {fresh : Bool} {model : Model} {x y : Job} {xs ys : List Job}

theorem result (p : Plan b) (supply : Captured.Supply b c pool) (cov : Descriptor.covered b)
    (h : Complete b img c r s t) (state : Mark.Classified b c s.mem) : Result b c r t := by
  obtain ⟨stored,totalAt,count⟩ := totals p supply h
  refine ⟨⟨finalState p supply cov h state,stored,totalAt,count,size_exact p supply,total p supply cov List.suffix_rfl,h.unlocked,
    fun _ frame => allocated p supply cov frame,?_,distinct p supply cov⟩,h.returned⟩
  intro x y pos first second left right
  apply unique p supply cov _ _ left right
  · exact (member ..).mp first
  · exact (member ..).mp second

end M0.Runtime.FrameAllocator.Drain
