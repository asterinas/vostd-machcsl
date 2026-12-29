import M0.Runtime.Metadata.Borrow.Choose.Decision

/-! Follow one of three edges. A failed low test reaches the high test,
and only failure of both tests goes to the common error exit. The choice
is related to the same cursor transition as the other early allocations. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL M0.Early M0.Mapped M0.Allocator Pools
open Allocation (imageBank)
open Reserve (Level lowPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def sites (l : Level) (c : Cursors) :=
  checks l .low ++
    if fits c.low then finish l .low else
      checks l .high ++ (if fits c.high then finish l .high else [])

theorem covered (l : Level) (c : Cursors) : ∀ x ∈ Early.code (sites l c), x ∈ rowsAt l := by
  intro x hx
  unfold sites at hx
  split at hx
  · simp only [rowsAt,Early.code,List.map_append,List.mem_append] at hx ⊢
    grind only
  split at hx <;>
    simp only [rowsAt,Early.code,List.map_append,List.map_nil,List.mem_append,List.not_mem_nil] at hx ⊢ <;>
    grind only

variable {s t : State} {c : Cursors} {k : Lane} {l : Level}

private theorem low (h : fits c.low = true) :
    pick c = some .low ∧ c.step 4096 = (some c.low.tail,advance c .low) :=
  ⟨by rw [pick,ite_eq_left h], Cursors.stepLow (of_decide_eq_true h)⟩

private theorem high (miss : fits c.low ≠ true) (h : fits c.high = true) :
    pick c = some .high ∧ c.step 4096 = (some c.high.tail,advance c .high) :=
  ⟨by rw [pick,ite_eq_right miss,ite_eq_left h],
    Cursors.stepHigh (Nat.lt_of_not_le (fun fit => miss (decide_eq_true fit))) (of_decide_eq_true h)⟩

private theorem short (lo : fits c.low ≠ true) (hi : fits c.high ≠ true) :
    pick c = none ∧ c.step 4096 = (none,c) :=
  ⟨by rw [pick,ite_eq_right lo,ite_eq_right hi],
    Cursors.stepFail (Nat.lt_of_not_le (fun fit => lo (decide_eq_true fit)))
      (Nat.lt_of_not_le (fun fit => hi (decide_eq_true fit)))⟩

theorem step (chosen : pick c = some k) :
    c.step 4096 = (some (pool c k).tail,advance c k) := by
  by_cases lo : fits c.low = true
  · obtain rfl := Option.some.inj (chosen.symm.trans (low lo).1)
    exact (low lo).2
  by_cases hi : fits c.high = true
  · obtain rfl := Option.some.inj (chosen.symm.trans (high lo hi).1)
    exact (high lo hi).2
  rw [(short lo hi).1] at chosen
  contradiction

theorem exhausted (chosen : pick c = none) : c.step 4096 = (none,c) := by
  by_cases lo : fits c.low = true
  · rw [(low lo).1] at chosen
    contradiction
  by_cases hi : fits c.high = true
  · rw [(high lo hi).1] at chosen
    contradiction
  exact (short lo hi).2

private theorem accept {a : Cursor} (l : Level) (h : CanTest t k a) (fitsPage : fits a = true) :
    Early.run (startPC l k) t (checks l k ++ finish l k) imageBank =
      some (commitPC l,selected l k a t) := by
  have body := test l h
  rw [ite_eq_left fitsPage] at body
  exact Early.run_chain body (finishRun l h)

private theorem selectedPost (l : Level) (picked : pick c = some k)
    (mem : t.mem = s.mem) (keep : Keeps s.regs t.regs) :
    Post s (selected l k (pool c k) t) c := by
  refine ⟨mem,keep.trans (selectedKeep t l k _),?_,?_⟩
  · intro j hj
    obtain rfl := Option.some.inj (hj.symm.trans picked)
    rfl
  intro j hj
  obtain rfl := Option.some.inj (hj.symm.trans picked)
  cases l <;> rfl

theorem run (l : Level) (h : Ready s c) :
    ∃ t, Early.run (lowPC l) s (sites l c) imageBank = some (dest l c,t) ∧ Post s t c := by
  have lo : CanTest s .low c.low := ⟨h.alloc,h.pad,h.low⟩
  by_cases first : fits c.low = true
  · obtain ⟨picked,steps⟩ := low first
    rw [sites,ite_eq_left first,dest,steps]
    exact ⟨_,accept l lo first,selectedPost l picked rfl (Keeps.refl _)⟩
  let u := tested l .low c.low s
  have skipped : Early.run (lowPC l) s (checks l .low) imageBank = some (highPC l,u) := by
    simpa only [startPC,shortPC,u,ite_eq_right first] using test l lo
  have ke : Keeps s.regs u.regs := testedKeep s l .low c.low
  have hi : CanTest u .high c.high := by
    refine ⟨(ke 21 (by decide)).trans h.alloc,?_,h.high⟩
    rw [ke 2 (by decide)]
    exact h.pad
  rw [sites,ite_eq_right first]
  by_cases second : fits c.high = true
  · obtain ⟨picked,steps⟩ := high first second
    rw [ite_eq_left second,dest,steps]
    exact ⟨_,Early.run_chain skipped (accept l hi second),selectedPost l picked rfl ke⟩
  obtain ⟨picked,steps⟩ := short first second
  have fail := test l hi
  rw [ite_eq_right second] at fail
  rw [ite_eq_right second,List.append_nil,dest,steps]
  refine ⟨_,Early.run_chain skipped fail,rfl,ke.trans (testedKeep u l .high c.high),?_,?_⟩ <;> simp [picked]

end M0.Runtime.Metadata.Borrow.Choose
