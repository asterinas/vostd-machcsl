import M0.Runtime.Early.EarlyChosen

/-! The static list contains exactly the fetched instructions. The
dynamic certificate visits every basic block at least once. -/

namespace M0.Early

open M0.Bare

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-- Track visits with one bit per halfword of the low 18 address bits.
Even if two different code pages collide, a positive result proves that
the original addresses are distinct. -/
def pcIndex (a : Addr) := a.toNat % 0x40000 / 2

def fresh (seen : Nat) : List Addr → Bool
  | [] => true
  | x :: xs => !seen.testBit (pcIndex x) &&
      fresh (seen ||| (1 <<< pcIndex x)) xs

theorem fresh_sound (seen : Nat) (xs : List Addr) (h : fresh seen xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, seen.testBit (pcIndex x) = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ht, hm⟩ := ih _ h.2
    constructor
    · rw [List.nodup_cons]
      refine ⟨fun hx => ?_, ht⟩
      have he := hm x hx
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self] at he
      simp at he
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      exact (Bool.or_eq_false_iff.mp ((Nat.testBit_or _ _ _).symm.trans (hm y hy))).1

theorem chosenNodup : (chosenRows.map Prod.fst).Nodup :=
  (fresh_sound 0 _ (by decide +kernel)).1

theorem replay_covers (table : Blocks) (schedule : List Nat)
    (h : (List.range table.length).isSublist schedule = true) {i : Site}
    (hi : i ∈ table.flatten) : i ∈ replay table schedule := by
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' := (List.isSublist_iff_sublist.mp h).subset (List.mem_range.mpr hj)
  apply List.mem_flatMap.mpr
  exact ⟨j, hj', by simpa only [List.getElem?_eq_getElem hj, Option.getD_some] using hm⟩

theorem chosenVisited : ∀ x ∈ chosenRows, x ∈ code chosenSites := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  change i ∈ callSites ++ replay Sites.all route
  exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right
    (replay_covers Sites.all route (by decide +kernel)))

end M0.Early
