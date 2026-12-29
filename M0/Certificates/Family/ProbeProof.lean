import M0.Certificates.Family.Induction

/-! Export the same ISA result for every compatible RAM bank, hart ID
assignment and timebase. Status bytes stay visible to the probe mask.
The more general status theorem can also change those bytes. -/
namespace M0.Runtime.Reloc
open MachCSL Family

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem fields_subset (src : File) {k : Family.Hole}
    (h : k ∈ Family.editableFields src false) : k ∈ Family.editableFields src true := by
  rcases List.mem_append.mp h with h | h
  case inr => exact List.mem_append_right _ h
  apply List.mem_append_left
  unfold Family.cpuFields at h ⊢
  split <;> rename_i eq
  · rw [eq] at h
    exact h
  rw [eq] at h
  simp only [List.mem_append,List.mem_flatMap] at h ⊢
  rcases h with head | ⟨node,hn,hit⟩
  · exact .inl head
  refine .inr ⟨node,hn,?_⟩
  split at hit <;> rename_i cpu
  · rw [ite_eq_left cpu]
    simpa only [Bool.false_eq_true,ite_false,List.append_nil] using
      List.mem_append_left _ hit
  rw [ite_eq_right cpu]
  exact hit

theorem Family.Agreement.toScan {src dt : File}
    (a : Agreement (probeMask src) src dt) : Agreement (scanMask src) src dt :=
  ⟨a.size,a.header,fun j hj guard =>
    a.bytes j hj ⟨guard.1, fun k hk => guard.2 k (fields_subset src hk)⟩⟩

namespace Feature

def Plan.stable (p : Plan) (src : File) :=
  p.supports src src && p.rounds.all fun r =>
    decide (r.pos + 5 ≤ src.size ∧ (probeMask src).outside r.pos 5)

variable {img : Image} {src dt : File} {p : Plan}

theorem stableHit (a : Agreement (probeMask src) src dt) {r : Round} {width : StatusWidth}
    (ok : r.pos + width.size ≤ src.size ∧ (probeMask src).outside r.pos width.size) (b : Bool) :
    hit src dt r.pos b width = hit src src r.pos b width := by
  unfold hit
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range]
  have eq (j : Nat) (lt : j < width.size) : dt.byte (r.pos+j) = src.byte (r.pos+j) :=
    a.bytes _ (by omega) (Mask.sub ok.2 lt)
  exact ⟨fun f j lt => by rw [← eq j lt]; exact f j lt,
    fun f j lt => by rw [eq j lt]; exact f j lt⟩

/-- Agreement on the visible status fields determines each branch,
including the exact block count. The callback may require that every
target-enabled slot was also enabled in the source. -/
theorem Plan.transfer (stable : p.stable src = true)
    (run : ∀ {dt : File}, Agreement (scanMask src) src dt →
      (∀ r ∈ p.rounds, r.enabled src dt = true → r.enabled src src = true) →
      p.supports src dt = true → Verified img dt (p.blocks src dt)) :
    Family.FeatureProof img src (p.blocks src src) := by
  intro dt a
  simp only [Plan.stable,Plan.supports,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.any_eq_true] at stable
  obtain ⟨⟨allows,active⟩,clear⟩ := stable
  have same (r : Round) (hr : r ∈ p.rounds) := stableHit (width := .usual) a (clear r hr)
  have supports : p.supports src dt = true := by
    simp only [Plan.supports,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
    refine ⟨fun r hr => ?_,?_⟩
    · unfold Round.supports Round.enabled
      rw [same r hr true,same r hr false]
      exact allows r hr
    obtain ⟨r,hr,h⟩ := active
    exact ⟨r,hr,(same r hr true).trans h⟩
  have eq : p.blocks src dt = p.blocks src src := by
    unfold Plan.blocks
    congr 2
    apply List.map_congr_left
    intro r hr
    unfold Round.blocks Round.enabled
    rw [same r hr true]
  rw [← eq]
  exact run a.toScan (fun r hr h => (same r hr true).symm.trans h) supports

theorem Plan.evidence (valid : p.valid img src) (stable : p.stable src = true) :
    Family.FeatureProof img src (p.blocks src src) :=
  Plan.transfer stable fun a _ => Plan.verify valid a

end Feature
end M0.Runtime.Reloc
