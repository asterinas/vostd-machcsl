import M0.Runtime.Kspace.Pool.Success.Spec
import M0.Runtime.Kspace.Pool.Choose.Proof
import M0.Runtime.Kspace.Pool.Finish.Preserve

/-! The stack scratch space, ID counter and global list array are
distinct. Tracking data lies above the array. CPU-local lists and
the lock lie between it and the counter. Capture both cases. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

structure Effect (m n : Memory) (sp : PAddr := Miss.stack) : Prop extends Shape m n where
  keep : ∀ {q len x}, Word m q len x → OutsideAt sp q len → Word n q len x

variable {b : BootConfig} {s u t : State} {a : PAddr} {req k : Nat} {m : Model}
    {before mid after : Memory} {sp : PAddr}

theorem Effect.trans (e : Effect before mid sp) (f : Effect mid after sp) : Effect before after sp :=
  ⟨e.toShape.trans f.toShape,fun w ok => f.keep (e.keep w ok) ok⟩

structure Layout (sp : PAddr) : Prop where
  drop : Finish.Drop.Layout sp
  split : Split.Layout sp

theorem Layout.above (layout : Layout sp) {q n}
    (ok : initRoPA.toNat ≤ q.toNat ∧ apart ListId.counter 8 q n ∧
      apart buddyListsPA buddyListBytes q n ∧ q.toNat + n ≤ Input.Tail.apPA.toNat :=
        by decide +kernel) : OutsideAt sp q n :=
  ⟨.inl (Nat.le_trans layout.drop.below ok.1),
    .inl (Nat.le_trans layout.split.below ok.1),ok.2⟩

theorem Effect.dispatch (e : Effect before after sp) (layout : Layout sp)
    (d : Finish.Dispatch before) :
    Finish.Dispatch after :=
  ⟨e.keep d.destructor layout.above,e.keep d.callback layout.above⟩

theorem Effect.track (e : Effect before after sp) (layout : Layout sp)
    (h : Track.Published (Track.region b) before) :
    Track.Published (Track.region b) after :=
  ⟨e.keep h.beginAt layout.above,e.keep h.endAt layout.above⟩

theorem Effect.saved {r : RegMap} (e : Effect before after)
    (old : Callee.Frame.Saved Miss.Frame.frameSize Miss.stack r before) :
    Callee.Frame.Saved Miss.Frame.frameSize Miss.stack r after := by
  have checks : ∀ i ∈ Callee.Frame.slots Miss.Frame.frameSize,
      Outside (physical (Miss.stack + i.2.signExtend 64)) 8 := by decide +kernel
  exact fun i hi => ⟨(old i hi).1,e.keep (old i hi).2 (checks i hi)⟩

private theorem header {q n} (ok : OutsideAt sp q n) (small : k < 32)
    {off} (field : off ∈ [0,8,16,24]) : apart (PushFront.field k off) 8 q n := by
  have bounds := Lists.fieldBounds small field
  have sep := ok.2.2.2.1
  unfold apart at sep ⊢
  omega

theorem removeEffect (p : Plan b) {xs id} (h : Remove.Ready b s req k a xs id)
    (post : Remove.Post b s u req k a xs id) : Effect s.mem u.mem sp := by
  refine ⟨post.effect.toShape,?_⟩
  intro q n x old ok
  have low := ok.2.2.2.2
  refine post.effect.keep old (header ok h.small (by decide)) ?_
    (.inr (Nat.le_trans low (post.frame.afterDataAt p 0 (by decide))))
    (header ok h.small (by decide))
    (.inr (Nat.le_trans low (post.frame.afterDataAt p 7 (by decide))))
  cases xs with
  | nil => exact header ok h.small (off := 8) (by decide)
  | cons y ys =>
    exact .inr (Nat.le_trans low (h.bucket.chain.2.1.frame.afterDataAt p 1 (by decide)))

theorem splitEffect (p : Plan b) (h : Split.Ready b u a sp req k m)
    (post : Split.Post b u t a sp req k m) : Effect u.mem t.mem sp := by
  refine ⟨post.effect.toShape,?_⟩
  intro q n x old ok
  obtain ⟨_,stack,id,sep,low⟩ := ok
  refine post.effect.keep old stack
    (.inr (Nat.le_trans low (h.interior.frame.afterDataAt p 2 (by decide)))) id ?_ ?_
  · intro i _ hi
    have bound := PushFront.lower (Nat.lt_trans hi h.small)
    have up : PushFront.totalPA.toNat ≤ buddyListsPA.toNat + buddyListBytes := by decide +kernel
    unfold apart at sep ⊢
    omega
  intro i _ hi
  exact .inr (Nat.le_trans low ((h.interior.half h.small hi).frame.afterDataAt p 0 (by decide)))

theorem finishEffect (p : Plan b) {split total} (h : Finish.Ready b u split req a sp total)
    (post : Finish.Post b u t req a sp total) : Effect u.mem t.mem sp := by
  refine ⟨post.shape,?_⟩
  intro q n x old ok
  obtain ⟨stack,_,_,sep,low⟩ := ok
  refine post.keep old ?_ (.inr (Nat.le_trans low (h.frame.afterData p))) stack
  change apart Buddy.totalPA 8 q n
  have bound : buddyListsPA.toNat ≤ Buddy.totalPA.toNat ∧
      Buddy.totalPA.toNat + 8 ≤ buddyListsPA.toNat + buddyListBytes := by decide +kernel
  unfold apart at sep ⊢
  omega

end M0.Runtime.Kspace.Pool.Success
