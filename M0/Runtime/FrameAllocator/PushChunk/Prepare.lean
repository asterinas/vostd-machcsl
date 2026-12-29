import M0.Runtime.FrameAllocator.PushChunk.Spec
import M0.Runtime.FrameAllocator.PushFront.Effects

/-! Derive the exact register and memory interface at the neighbour
probe. The updates through the descriptor mapping end immediately
before its list tag, so no tracked tag can have changed. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {s t : State} {lo id total : PAddr} {k : Nat}

theorem claimed {m n : Memory} (k : Nat) (edit : Writes m n (Slot.pa b lo 0) 56) :
    PushFront.Effect b lo k m n :=
  ⟨edit.toShape,fun word _ _ _ sep =>
    (edit.widen (Nat.le_refl _) (by omega)).keep word sep⟩

theorem Start.descriptor {a x : PAddr} {j : Nat} (out : Start b s t lo k) (p : Plan b)
    (frame : Slot.Frame b lo) (other : Slot.Frame b a) (diff : lo ≠ a)
    (old : Word s.mem (Slot.pa b a j) 8 x) (hj : j < 8 := by decide) :
    Word t.mem (Slot.pa b a j) 8 x := by
  have above := other.afterDataAt p j hj
  obtain ⟨_,enter,step⟩ := out.trace
  exact (step.writes.widen (Nat.le_refl _) (by omega)).keep
    (enter.keep old (.inl (Nat.le_trans (by decide +kernel) above))
      (.inl (Nat.le_trans (by decide +kernel) above)))
    (PushFront.distinct p frame other diff j hj)

theorem Start.tag {a x : PAddr} (out : Start b s t lo k) (p : Plan b)
    (frame : Slot.Frame b lo) (f : Slot.Frame b a) (old : Word s.mem (Slot.pa b a 7) 8 x) :
    Word t.mem (Slot.pa b a 7) 8 x := by
  obtain ⟨_,enter,step⟩ := out.trace
  apply step.writes.keep (enter.keep old
    (.inl (Nat.le_trans (by decide +kernel) (f.afterDataAt p 7 (by decide))))
    (.inl (Nat.le_trans (by decide +kernel) (f.afterDataAt p 7 (by decide)))))
  rw [apart,frame.pa_eq p 0 (by decide),f.pa_eq p 7 (by decide)]
  omega

theorem Start.field {off : PAddr} {value : BitVec 64} (out : Start b s t lo k) (p : Plan b)
    (frame : Slot.Frame b lo) (small : k < 32)
    (old : Word s.mem (PushFront.field k off) 8 value) (ok : off ∈ [0,8,16,24] := by decide) :
    Word t.mem (PushFront.field k off) 8 value := by
  have lay := PushFront.layout p frame small
  exact out.keep p frame old
    (.inl (Nat.le_trans (by decide +kernel) (lay.afterCounter off ok)))
    (.inl (Nat.le_trans (by decide +kernel) (lay.afterCounter off ok)))
    (Nat.le_trans (lay.beforeTotal off ok) (by decide +kernel))

theorem Start.saved (out : Start b s t lo k) (layout : PushFront.Layout b lo k) :
    Callee.Frame.Saved 192 Insert.sp s.regs t.mem := by
  obtain ⟨_,enter,step⟩ := out.trace
  exact (claimed k step.writes).saved layout enter.saved

theorem Start.inputsOf (out : Start b s t lo k) (small : k < 32) (frame : Slot.Frame b lo) :
    Probe.Inputs t lo k := by
  obtain ⟨_,enter,step⟩ := out.trace
  exact ⟨(step.keeps 2 (by decide)).trans enter.spAt,step.pool.trans enter.set,
    (step.keeps 9 (by decide)).trans enter.cursor,(step.keeps 18 (by decide)).trans enter.order,
    (step.keeps 19 (by decide)).trans enter.bytes,(step.keeps 27 (by decide)).trans enter.set,
    small,frame.aligned⟩

theorem Start.inputs (out : Start b s t lo k) (h : Ready b s lo k id total) :
    Probe.Inputs t lo k := out.inputsOf h.insert.small h.frame

theorem Start.gp (out : Start b s t lo k) : t.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,enter,step⟩ := out.trace
  exact (step.keeps 3 (by decide)).trans enter.gp

theorem Start.space (out : Start b s t lo k) : Walk.StackSpace t.mem := by
  obtain ⟨_,enter,step⟩ := out.trace
  exact fun hit => step.writes.has (enter.space hit)

theorem Start.search (out : Start b s t lo k) (p : Plan b)
    (small : k < 32) (frame : Slot.Frame b lo)
    (pub : Track.Published (Track.region b) s.mem) (tag : Probe.Different b s.mem lo k id) :
    Probe.Search b t lo k id := by
  refine ⟨out.inputsOf small frame,⟨out.keep p frame pub.beginAt,out.keep p frame pub.endAt⟩,
    out.space,?_⟩
  intro peer
  obtain ⟨v,old,diff⟩ := tag peer
  exact ⟨v,out.tag p frame peer old,diff⟩

theorem Start.probe (out : Start b s t lo k) (p : Plan b) (h : Ready b s lo k id total) :
    Probe.Ready b t lo k id :=
  ⟨out.search p h.insert.small h.frame h.published h.tag,
    out.field p h.frame h.insert.small h.vacant.id,out.keep p h.frame h.counter,h.safe⟩

end M0.Runtime.FrameAllocator.PushChunk
