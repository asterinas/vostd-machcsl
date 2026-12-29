import M0.Runtime.FrameAllocator.Lists.Transport
import M0.Runtime.FrameAllocator.Account.Proof

/-! Initialize the concrete lists after the first lock acquisition,
or retain all existing lists through another complete log, method
dispatch, counter update and lock acquisition. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {m : Memory} {c : Pools.Cursors} {model : Lists.Model}
    {img : Image} {q s t : State} {lo hi : PAddr} {fresh : Bool}

theorem Lists.Stored.ofClassified (empty : Buddy.Empty m) (counter : Word m ListId.counter 8 1)
    (state : Mark.Classified b c m) : Lists.Stored b m .initial :=
  .initial empty counter (fun f => state.side f 7 (by decide) (by decide) (by decide))

namespace Account.Post
variable (charge : Post img q s t lo hi fresh)
include charge

theorem keepFromEntry {a k x} (old : Word q.mem a k x)
    (stack : apart initStackPA initStackSize a k := by decide +kernel)
    (serial : apart Rust.serialPA 4 a k := by decide +kernel)
    (counter : apart Feed.counter 8 a k := by decide +kernel)
    (lock : apart buddyLockPA 4 a k := by decide +kernel) : Word t.mem a k x := by
  obtain ⟨_,_,_,_,_,_,_,_,feed,log,_⟩ := charge.trace
  have part {p : PAddr} {n : Nat}
      (inside : initStackPA.toNat ≤ p.toNat ∧ p.toNat+n ≤ initStackPA.toNat + initStackSize
        := by decide +kernel) : apart p n a k := by unfold apart at *; omega
  exact charge.keep (log.footprint.keep (feed.keep old part part part part) part serial)
    stack serial counter lock

theorem descriptor (p : Plan b) {a} (frame : Slot.Frame b a) : Lists.Copy b q.mem t.mem a := by
  intro j x old ok
  have high := frame.afterDataAt p j ok
  exact charge.keepFromEntry old (.inl (Nat.le_trans (by decide +kernel) high))
    (.inl (Nat.le_trans (by decide +kernel) high)) (.inl (Nat.le_trans (by decide +kernel) high))
    (.inl (Nat.le_trans (by decide +kernel) high))

theorem cell (p : Plan b) {a} (frame : Slot.Frame b a) (old : Slot.Cell b q.mem a) :
    Slot.Cell b t.mem a := by
  obtain ⟨_,_,_,_,_,_,_,_,feed,log,_⟩ := charge.trace
  have copy : Lists.Copy b q.mem t.mem a := charge.descriptor p frame
  exact ⟨copy old.unused (by decide),charge.shape.has (log.footprint.has (feed.shape.has old.vtable)),
    fun j ok f v => copy (old.side j ok f v) ok⟩

end Account.Post

theorem Lists.Stored.account (old : Lists.Stored b q.mem model) (p : Plan b)
    (charge : Account.Post img q s t lo hi fresh) : Lists.Stored b t.mem model := by
  refine old.transport (charge.keepFromEntry old.source) (charge.keepFromEntry old.amount)
    ?_ (fun frame => charge.descriptor p frame)
  intro k cap off x word ok
  have low := (fieldBounds cap ok).1
  exact charge.keepFromEntry word (.inl (Nat.le_trans (by decide +kernel) low))
    (.inl (Nat.le_trans (by decide +kernel) low)) (.inl (Nat.le_trans (by decide +kernel) low))
    (.inl (Nat.le_trans (by decide +kernel) low))

end M0.Runtime.FrameAllocator
