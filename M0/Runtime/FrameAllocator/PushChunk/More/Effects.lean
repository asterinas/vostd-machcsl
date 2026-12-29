import M0.Runtime.FrameAllocator.PushChunk.More.Link
import M0.Runtime.FrameAllocator.PushChunk.Returned

/-! Inserting before a nonempty head preserves the list ID counter.
The only modification to an old descriptor is its predecessor link. -/
namespace M0.Runtime.FrameAllocator.PushChunk.More.Post
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {s t : State} {lo prev id len total tail : PAddr} {k : Nat}
    (out : Post b s t lo k prev id len total tail)

include out

theorem restored : Restored s t := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact ⟨finish.regs,finish.sp,finish.gp⟩

theorem list : PushFront.More.Occupied b t.mem k lo id (len+1) (total + Buddy.size k) tail := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.list

theorem first : Word t.mem (Slot.pa b lo 0) 8 (Unused.cursor prev) := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.first

theorem second : Word t.mem (Slot.pa b prev 1) 8 (Unused.cursor lo) := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.second

theorem order : Word t.mem (Slot.pa b lo 2) 8 (BitVec.ofNat 64 k) := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.order

theorem tag : Word t.mem (Slot.pa b lo 7) 8 id := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.tag

theorem ref : Word t.mem (Slot.pa b lo 5) 8 (-2) := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.ref

theorem vtable : Word t.mem (Slot.pa b lo 6) 8 Enlist.table := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  exact finish.vtable

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,_,start,probe,finish⟩ := out.trace
  obtain ⟨_,enter,step⟩ := start.trace
  obtain ⟨_,save,find⟩ := enter.trace
  exact save.toShape.trans (find.toShape.trans (step.writes.toShape.trans
    (probe.writes.toShape.trans finish.effect.toShape)))

theorem keepAt {a n x} (old : Word s.mem a n x)
    (orders : apart (PushFront.slot k) 32 a n)
    (desc : apart (Slot.pa b lo 0) 64 a n)
    (head : apart (Slot.pa b prev 1) 8 a n)
    (save : apart (physical (Insert.sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a n := by decide +kernel)
    (amount : apart PushFront.totalPA 8 a n := by decide +kernel) :
    Word t.mem a n x := by
  obtain ⟨_,_,start,probe,finish⟩ := out.trace
  obtain ⟨_,enter,step⟩ := start.trace
  have claimed : Writes _ _ (Slot.pa b lo 0) 64 := step.writes.widen (Nat.le_refl _) (by omega)
  exact finish.effect.keep (probe.writes.keep
    (claimed.keep (enter.keep old save scratch) desc) scratch) orders amount desc head

variable (p : Plan b) (frame : Slot.Frame b lo) (small : k < 32) (prior : Slot.Frame b prev)
include p frame small prior

theorem returned : Returned s t (total + Buddy.size k) := by
  obtain ⟨_,_,_,_,finish⟩ := out.trace
  refine ⟨out.restored,finish.space,out.shape,finish.list.total,?_⟩
  intro a n x old save scratch _ pool below
  obtain ⟨orders,amount⟩ := poolApart small pool
  exact out.keepAt old orders (.inr (Nat.le_trans below (frame.afterDataAt p 0 (by decide))))
    (.inr (Nat.le_trans below (prior.afterDataAt p 1 (by decide)))) save scratch amount

theorem counter {x : PAddr} (old : Word s.mem ListId.counter 8 x) :
    Word t.mem ListId.counter 8 x :=
  out.keepAt old (.inr (PushFront.layout p frame small).counter)
    (.inr (Nat.le_trans (by decide +kernel) (frame.afterDataAt p 0 (by decide))))
    (.inr (Nat.le_trans (by decide +kernel) (prior.afterDataAt p 1 (by decide))))

theorem descriptorAt {a : PAddr} (other : Slot.Frame b a) (diff : lo ≠ a)
    {j : Nat} {x : PAddr} (old : Word s.mem (Slot.pa b a j) 8 x)
    (sep : prev ≠ a ∨ j ≠ 1) (hj : j < 8 := by decide) :
    Word t.mem (Slot.pa b a j) 8 x := by
  have above := other.afterDataAt p j hj
  have bound := (PushFront.lower small).2
  have head : apart (Slot.pa b prev 1) 8 (Slot.pa b a j) 8 := by
    rw [apart,prior.pa_eq p 1 (by decide),other.pa_eq p j hj]
    rcases sep with ne | ne
    · have apart := PushFront.distinct p prior other ne j hj
      rw [M0.apart,prior.pa_eq p 0 (by decide),other.pa_eq p j hj] at apart
      omega
    · omega
  exact out.keepAt old (.inl (Nat.le_trans bound (Nat.le_trans (by decide +kernel) above)))
    (PushFront.distinct p frame other diff j hj) head
    (.inl (Nat.le_trans (by decide +kernel) above)) (.inl (Nat.le_trans (by decide +kernel) above))
    (.inl (Nat.le_trans (by decide +kernel) above))

theorem descriptor {a : PAddr} (other : Slot.Frame b a) (diff : lo ≠ a) (ne : prev ≠ a)
    {j : Nat} {x : PAddr} (old : Word s.mem (Slot.pa b a j) 8 x)
    (hj : j < 8 := by decide) : Word t.mem (Slot.pa b a j) 8 x :=
  out.descriptorAt p frame small prior other diff old (.inl ne) hj

theorem priorField (diff : lo ≠ prev) {j : Nat} {x : PAddr}
    (old : Word s.mem (Slot.pa b prev j) 8 x)
    (hj : j < 8 := by decide) (hne : j ≠ 1 := by decide) : Word t.mem (Slot.pa b prev j) 8 x :=
  out.descriptorAt p frame small prior prior diff old (.inr hne) hj

theorem field {j : Nat} (other : j < 32) (diff : k ≠ j)
    {off x : PAddr} (old : Word s.mem (PushFront.field j off) 8 x)
    (ok : off ∈ [0,8,16,24] := by decide) : Word t.mem (PushFront.field j off) 8 x := by
  have lay := PushFront.layout p frame other
  have low := lay.afterCounter off ok
  exact out.keepAt old (orderApart small other diff (lay.fieldBound off ok))
    (.inr (lay.before off 0 ok (by decide)))
    (.inr ((PushFront.layout p prior other).before off 1 ok (by decide)))
    (.inl (Nat.le_trans (by decide +kernel) low)) (.inl (Nat.le_trans (by decide +kernel) low))
    (.inr (lay.beforeTotal off ok))

end M0.Runtime.FrameAllocator.PushChunk.More.Post
