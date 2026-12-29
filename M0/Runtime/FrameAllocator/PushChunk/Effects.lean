import M0.Runtime.FrameAllocator.PushChunk.Link
import M0.Runtime.FrameAllocator.PushChunk.Returned

/-! The caller can use the returned registers, the new singleton and
the exact write footprint without unpacking intermediate machine states.
The same rules preserve arbitrary spans and all enclosing stack slots. -/
namespace M0.Runtime.FrameAllocator.PushChunk.Post
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {s t : State} {lo id total : PAddr} {k : Nat}
    (out : Post b s t lo k id total)

include out

theorem restored : Restored s t := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact ⟨finish.regs,finish.sp,finish.gp⟩

theorem list : PushFront.Singleton b t.mem lo k id total := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.list

theorem space : Walk.StackSpace t.mem := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.space

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,_,start,probe,finish⟩ := out.trace
  obtain ⟨_,enter,step⟩ := start.trace
  obtain ⟨_,save,find⟩ := enter.trace
  obtain ⟨_,_,lookup,inc,assign⟩ := probe.trace
  exact save.toShape.trans (find.toShape.trans (step.writes.toShape.trans (lookup.toShape.trans
    (inc.toShape.trans (assign.toShape.trans finish.effect.toShape)))))

variable (p : Plan b) (frame : Slot.Frame b lo) (small : k < 32)
include p frame small

theorem keepAt {a n x} (old : Word s.mem a n x)
    (orders : apart (PushFront.slot k) 32 a n)
    (desc : apart (Slot.pa b lo 0) 64 a n)
    (save : apart (physical (Insert.sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a n := by decide +kernel)
    (counter : apart ListId.counter 8 a n := by decide +kernel)
    (amount : apart PushFront.totalPA 8 a n := by decide +kernel) :
    Word t.mem a n x := by
  obtain ⟨_,_,start,probe,finish⟩ := out.trace
  obtain ⟨_,enter,step⟩ := start.trace
  obtain ⟨_,_,lookup,inc,assign⟩ := probe.trace
  have first := (claimed k step.writes).keep (enter.keep old save scratch) counter orders amount desc
  have afterProbe := (probed (PushFront.layout p frame small) inc assign).keep
    (lookup.keep first scratch) counter orders amount desc
  exact finish.effect.keep afterProbe counter orders amount desc

theorem returned : Returned s t (total + Buddy.size k) := by
  refine ⟨out.restored,out.space,out.shape,out.list.amount,?_⟩
  intro a n x old save scratch counter pool below
  obtain ⟨orders,amount⟩ := poolApart small pool
  exact out.keepAt p frame small old orders
    (.inr (Nat.le_trans below (frame.afterDataAt p 0 (by decide)))) save scratch counter amount

/-- Distinct tracked frame addresses occupy disjoint 64-byte records. -/
theorem descriptor {a : PAddr} (other : Slot.Frame b a) (diff : lo ≠ a)
    {j : Nat} {x : PAddr} (old : Word s.mem (Slot.pa b a j) 8 x)
    (hj : j < 8 := by decide) : Word t.mem (Slot.pa b a j) 8 x := by
  have above := other.afterDataAt p j hj
  have bound := (PushFront.lower small).2
  have distinct := PushFront.distinct p frame other diff j hj
  exact out.keepAt p frame small old
    (.inl (Nat.le_trans bound (Nat.le_trans (by decide +kernel) above))) distinct
    (.inl (Nat.le_trans (by decide +kernel) above)) (.inl (Nat.le_trans (by decide +kernel) above))
    (.inl (Nat.le_trans (by decide +kernel) above)) (.inl (Nat.le_trans (by decide +kernel) above))

theorem tag {a : PAddr} {x : PAddr} (other : Slot.Frame b a) (diff : lo ≠ a)
    (old : Word s.mem (Slot.pa b a 7) 8 x) : Word t.mem (Slot.pa b a 7) 8 x :=
  out.descriptor p frame small other diff old

theorem side {a : PAddr} (other : Slot.Frame b a) (diff : lo ≠ a)
    (old : Slot.Side b s.mem a) : Slot.Side b t.mem a :=
  fun j hj nc nt => out.descriptor p frame small other diff (old j hj nc nt) hj

theorem cell {a : PAddr} (other : Slot.Frame b a) (diff : lo ≠ a)
    (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a :=
  ⟨out.descriptor p frame small other diff old.unused,out.shape.has old.vtable,
    out.side p frame small other diff old.side⟩

/-- An insertion changes a single order. All four fields of any other
    order are reusable, whether its list is vacant or occupied. -/
theorem field {j : Nat} (other : j < 32) (diff : k ≠ j)
    {off x : PAddr} (old : Word s.mem (PushFront.field j off) 8 x)
    (ok : off ∈ [0,8,16,24] := by decide) : Word t.mem (PushFront.field j off) 8 x := by
  have lay := PushFront.layout p frame other
  have pos := lay.fieldBound off ok
  have low := lay.afterCounter off ok
  exact out.keepAt p frame small old (orderApart small other diff pos)
    (.inr (lay.before off 0 ok (by decide)))
    (.inl (Nat.le_trans (by decide +kernel) low)) (.inl (Nat.le_trans (by decide +kernel) low))
    (.inl low) (.inr (lay.beforeTotal off ok))

end M0.Runtime.FrameAllocator.PushChunk.Post
