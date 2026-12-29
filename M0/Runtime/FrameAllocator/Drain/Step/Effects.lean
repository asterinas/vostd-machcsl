import M0.Runtime.FrameAllocator.Drain.Step.Proof
import M0.Runtime.FrameAllocator.Lists.Trace

/-! Carry the updated lists, early metadata publication and untouched
descriptors into the following iteration. The job determines the
exact model, including the order in which its blocks were inserted. -/
namespace M0.Runtime.FrameAllocator.Drain.Step
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools M0.Regions.Normalize
open Chunk
open Schedule (Job)
open Advance (value)
open Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def result (b : BootConfig) (c : Cursors) (x : Job) (model : Model) :=
  model.feed (value b c x).lo (bytes b c x)

namespace Post
variable {b : BootConfig} {c : Cursors} {x : Job} {xs : List Job} {root : RegMap}
    {model : Model} {s t : State} (step : Post b c x xs root model s t)
include step

theorem range : Buddy.Range (value b c x).lo (bytes b c x) := by
  obtain ⟨_,_,_,_,loop,_⟩ := step.trace
  exact loop.computed.1.range

theorem finish : (value b c x).lo.toNat + (bytes b c x).toNat = (value b c x).hi.toNat := by
  have bound := step.range.bound
  rw [← BitVec.toNat_add_of_lt (by omega),bytes,BitVec.add_comm,BitVec.sub_add_cancel]

theorem lists (p : Plan b) : Lists.Stored b t.mem (result b c x model) := by
  obtain ⟨_,_,_,_,loop,release,it⟩ := step.trace
  obtain ⟨_,publish,unlock⟩ := release.writes
  exact ((loop.lists.keep p publish).keep p unlock).keep p it.edit.broad

theorem prior : Prefix (result b c x model) (value b c x).hi (value b c x).hi := by
  obtain ⟨_,_,_,_,loop,_⟩ := step.trace
  exact loop.prior

theorem total : (result b c x model).amount = model.amount + bytes b c x := by
  obtain ⟨_,_,_,_,loop,_⟩ := step.trace
  exact loop.amount

theorem cell (p : Plan b) {a : PAddr} (frame : Slot.Frame b a)
    (old : Slot.Cell b s.mem a) (later : (value b c x).hi ≤ a) : Slot.Cell b t.mem a := by
  obtain ⟨_,_,_,_,loop,release,it⟩ := step.trace
  have kept := loop.cell frame old (Nat.le_trans (Nat.le_of_eq step.finish) later)
  obtain ⟨_,publish,unlock⟩ := release.writes
  have saved := kept.keep publish (frame.below p)
  exact (saved.keep unlock (frame.below p)).keep it.edit.broad (frame.below p)

theorem published : Word t.mem buddySizePA 8 (model.amount + bytes b c x) := by
  obtain ⟨_,_,_,_,_,release,it⟩ := step.trace
  exact it.edit.keep release.published

theorem unlocked : Word t.mem buddyLockPA 4 0 := by
  obtain ⟨_,_,_,_,_,release,it⟩ := step.trace
  exact it.edit.keep release.unlocked

theorem amount : Word t.mem ReturnAdd.totalPA 8 (model.amount + bytes b c x) := by
  obtain ⟨_,_,_,_,_,release,it⟩ := step.trace
  exact it.edit.keep release.count

theorem keep {a k z} (old : Word s.mem a k z)
    (stack : apart initStackPA initStackSize a k := by decide +kernel)
    (counter : apart ListId.counter 8 a k := by decide +kernel)
    (pool : apart buddyLockPA buddyPoolBytes a k ∧ apart buddySizePA 8 a k := by decide +kernel)
    (below : a.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Word t.mem a k z := by
  obtain ⟨_,_,_,_,loop,release,it⟩ := step.trace
  have live {v : PAddr} {n : Nat}
      (sub : initStackPA.toNat ≤ v.toNat ∧ v.toNat+n ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
      apart v n a k := by unfold apart at *; omega
  have bundle {v : PAddr} {n : Nat}
      (sub : buddyLockPA.toNat ≤ v.toNat ∧ v.toNat+n ≤ buddyLockPA.toNat + buddyPoolBytes := by decide +kernel) :
      apart v n a k := by unfold apart at *; omega
  exact it.edit.keep (release.keep (loop.keep old live live counter bundle below) pool.2 bundle) live live

theorem ro {img : Image} (old : ReadOnly img s.mem) : ReadOnly img t.mem := by
  intro a k hit
  have span : initRoPA.toNat ≤ a.toNat ∧ a.toNat + k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  have sep : apart initStackPA initStackSize initRoPA initRoSize ∧
      apart ListId.counter 8 initRoPA initRoSize ∧ apart buddyLockPA buddyPoolBytes initRoPA initRoSize ∧
      apart buddySizePA 8 initRoPA initRoSize ∧ initRoPA.toNat + initRoSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  unfold apart at sep
  refine step.keep (old hit) ?_ ?_ ⟨?_,?_⟩ ?_ <;> (try unfold apart) <;> omega

theorem serial (old : Word s.mem Rust.serialPA 4 2) : Word t.mem Rust.serialPA 4 2 :=
  step.keep old

theorem track (old : Track.Published (Track.region b) s.mem) :
    Track.Published (Track.region b) t.mem :=
  ⟨step.keep old.beginAt,step.keep old.endAt⟩

end Post
end M0.Runtime.FrameAllocator.Drain.Step
