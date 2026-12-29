import M0.Runtime.FrameAllocator.Feed.Spec
import M0.Runtime.FrameAllocator.Buddy
import M0.Runtime.Format.Rules
import M0.Runtime.Metadata.Borrow.Preserve

/-! Keep the complete read-only ELF span available for subsequent log
formatting and allocator lookups. The same stack-write rule preserves
the serial state, dispatch flags and CPU-local words. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open Format (Literal)

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

def counter := physical KA.freeCounter

/-- The first invocation sees the entire pool cleared. Subsequent calls
need only the unlocked word before the lock is acquired. -/
def Available (m : Memory) (fresh : Bool) :=
  if fresh then Buddy.Clear m else Word m (buddyPA+8) 4 0

theorem Available.move {m t : Memory} {fresh : Bool} (h : Available m fresh)
    (keep : ∀ {a k}, Buddy.inside a k → Word m a k 0 → Word t a k 0) : Available t fresh := by
  cases fresh
  · exact keep (by unfold Buddy.inside; decide +kernel) h
  · exact Buddy.Clear.move h keep

structure Globals (img : Image) (m : Memory) (fresh : Bool := true) : Prop where
  ro : ReadOnly img m
  level : Word m Logger.logPA 1 8
  custom : Word m (Logger.logPA+24) 1 0
  serial : Word m Rust.serialPA 4 2
  current : Word m (KA.highPA KA.currentCpu) 4 0
  count : Has m counter 8
  available : Available m fresh
  source : fresh = true → Word m listIdPA 8 1

structure ImageOK (img : Image) : Prop where
  object : Literal img KA.frameAllocatorRef 8 KA.roStart
  vtable : Literal img (KA.frameAllocatorRef+8) 8 KA.roStart
  slot : Literal img (KA.roStart+0x28) 8 exitPC

variable {img : Image} {m t : Memory} {a x : PAddr} {n k : Nat}

theorem Globals.pool (h : Globals img m) : Buddy.Clear m := h.available

theorem Globals.listId (h : Globals img m) : Word m listIdPA 8 1 := h.source rfl

variable {fresh : Bool}

theorem Globals.idle (h : Globals img m fresh) : Word m (buddyPA+8) 4 0 := by
  cases fresh
  · exact h.available
  · exact h.pool (by unfold Buddy.inside; decide +kernel)

theorem Globals.method (h : Globals img m fresh) (code : ImageOK img) :
    Method m KA.roStart KA.roStart exitPC :=
  ⟨code.object.word h.ro,code.vtable.word h.ro,code.slot.word h.ro,by decide +kernel,by decide +kernel⟩

def fixed (a : PAddr) (k : Nat) : Prop :=
  initRoPA.toNat ≤ a.toNat ∧ a.toNat + k ≤ (Logger.logPA+24).toNat + 1 ∧
  apart preemptPA 4 a k ∧ apart Acquire.lockPA 24 a k ∧ apart trackingPA 16 a k

instance (a : PAddr) (k : Nat) : Decidable (fixed a k) := by unfold fixed; infer_instance

theorem fixed_pool (h : Buddy.inside a k) : fixed a k := by
  have full : fixed buddyPA buddySize := by decide +kernel
  unfold fixed apart at full ⊢
  unfold Buddy.inside at h
  omega

theorem Globals.transport (h : Globals img m fresh)
    (keep : ∀ {a k v}, Word m a k v → fixed a k → Word t a k v) : Globals img t fresh := by
  obtain ⟨v,count⟩ := h.count
  refine ⟨?_,keep h.level (by decide +kernel),keep h.custom (by decide +kernel),
    keep h.serial (by decide +kernel),keep h.current (by decide +kernel),
    ⟨v,keep count (by decide +kernel)⟩,Available.move h.available (fun here old => keep old (fixed_pool here)),
    fun init => keep (h.source init) (by decide +kernel)⟩
  intro p j hit
  have ro : fixed initRoPA initRoSize := by decide +kernel
  have sub : initRoPA.toNat ≤ p.toNat ∧ p.toNat+j ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  apply keep (h.ro hit)
  unfold fixed apart at ro ⊢
  omega

theorem Globals.keep (h : Globals img m fresh) (edit : Writes m t x n)
    (before : x.toNat+n ≤ initRoPA.toNat := by decide +kernel) : Globals img t fresh :=
  h.transport fun old safe => edit.keep old (.inl (Nat.le_trans before safe.1))

theorem Globals.take {s u : State} {b : Pools.Arena} {lo hi : PAddr}
    (h : Globals img s.mem fresh) (post : Take.Post s u b lo hi) : Globals img u.mem fresh := by
  apply h.transport
  intro a k v old safe
  refine post.keep old (.inl (Nat.le_trans ?_ safe.1))
    (.inr (Nat.le_trans safe.2.1 ?_)) (.inl (Nat.le_trans ?_ safe.1))
  all_goals decide +kernel

theorem Globals.log {s u : State} {lo hi : PAddr}
    (h : Globals img s.mem fresh) (post : Log.Post s u lo hi) : Globals img u.mem fresh := by
  apply h.transport
  intro a k v old safe
  apply post.keep old
  all_goals exact .inl (Nat.le_trans (by decide +kernel) safe.1)

end M0.Runtime.FrameAllocator.Feed
