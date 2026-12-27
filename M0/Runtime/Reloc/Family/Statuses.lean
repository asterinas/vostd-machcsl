import M0.Runtime.Reloc.Family.Induction
import M0.Runtime.Reloc.Family.CpuEdit

/-! Construct a target from independent decisions at any number of slots.
The function is keyed by the status property offset. Its values remain
symbolic in the ISA proof, including when RAM and hart IDs also change. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

abbrev Slots (src : File) (rs : List Round) : Prop :=
  (∀ r ∈ rs, 40 ≤ r.pos ∧ r.pos + 5 ≤ src.size ∧
    (⟨r.pos,5⟩ : Hole) ∈ (scanMask src).fields) ∧
  rs.Pairwise (fun r s => r.pos + 5 ≤ s.pos)

def assign (enabled : Nat → Bool) (base : File) : List Round → File
  | [] => base
  | r::rs => paint (assign enabled base rs) r.pos (enabled r.pos)

variable {src base : File} {rs : List Round} {p : Plan} {img : Image}
    (enabled : Nat → Bool)

theorem unchanged (a : Agreement (scanMask src) src base) (bounds : Slots src rs) :
    Agreement (scanMask src) src (assign enabled base rs) := by
  induction rs with
  | nil => exact a
  | cons r rs ih =>
    have field := bounds.1 r (.head _)
    have tail := ih ⟨fun s h => bounds.1 s (.tail _ h),(List.pairwise_cons.mp bounds.2).2⟩
    exact tail.write (field := ⟨r.pos,5⟩) field.2.2 field.1 _

private theorem packed (hp : Edit.packed base) :
    Edit.packed (assign enabled base rs) := by
  induction rs with
  | nil => exact hp
  | cons r rs ih => exact Edit.packed_write ih _ _ _

private theorem inside {x y : File} (hx : Edit.packed x) (hy : Edit.packed y)
    (pos n v : Nat) (bx : pos+n ≤ x.size) (by' : pos+n ≤ y.size)
    {j : Nat} (hj : j < n) :
    (Edit.write x pos n v).byte (pos+j) = (Edit.write y pos n v).byte (pos+j) := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [Edit.write,Edit.write]
    by_cases endByte : j = n
    · subst j
      rw [Edit.read_put _ _ _ (Edit.packed_write hx _ _ _) (by rw [Edit.size]; omega),
        Edit.read_put _ _ _ (Edit.packed_write hy _ _ _) (by rw [Edit.size]; omega)]
    rw [Edit.other _ _ _ _ (by omega),Edit.other _ _ _ _ (by omega)]
    exact ih _ (by omega) (by omega) (by omega)

theorem readback (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base) (bounds : Slots src rs)
    (r : Round) (hr : r ∈ rs) :
    hit src (assign enabled base rs) r.pos (enabled r.pos) = true := by
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq]
  intro j hj
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp bounds.2
    have nextSlots : Slots src rs := ⟨fun x h => bounds.1 x (.tail _ h),tail⟩
    rcases List.mem_cons.mp hr with rfl|mem
    · have room := (bounds.1 r (.head _)).2.1
      exact inside hs (packed enabled (rs := rs) hp) _ _ _ room
        (by rw [(unchanged enabled a nextSlots).size]; exact room) hj
    · have apart : s.pos+5 ≤ r.pos+j := by have := head _ mem; omega
      conv => rhs; rw [assign,paint,Edit.outside _ _ _ _ _ (.inr apart)]
      exact ih nextSlots mem

theorem allChoices (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base) (bounds : Slots src p.rounds)
    (one : ∃ r ∈ p.rounds, enabled r.pos = true) :
    p.supports src (assign enabled base p.rounds) = true := by
  rw [Plan.supports,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  have matchSlot := readback enabled a hs hp bounds
  constructor
  · intro r hr
    have ok := matchSlot r hr
    rw [Round.supports,Round.enabled,Bool.or_eq_true]
    cases e : enabled r.pos <;> rw [e] at ok
    · exact .inr ok
    · exact .inl ok
  obtain ⟨r,hr,selected⟩ := one
  exact ⟨r,hr,by simpa only [Round.enabled,selected] using matchSlot r hr⟩

/-- Every nonempty set of enabled slots in this layout, without
a trace hypothesis for that set. -/
theorem Plan.forAllStatuses (valid : p.valid img src)
    (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base) (bounds : Slots src p.rounds)
    (one : ∃ r ∈ p.rounds, enabled r.pos = true) :
    let dt := assign enabled base p.rounds
    Verified img dt (p.blocks src dt) :=
  Plan.verify valid (unchanged enabled a bounds) (allChoices enabled a hs hp bounds one)

end M0.Runtime.Reloc.Feature
