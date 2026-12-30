import M0.Certificates.Family.Queries.SkipTail.Spec

/-! Compute a padded child boundary from the input bytes. The high-level
walk ignores this entire run, preserving the stack and partial tree.
The two ELF routines use the same words with different continuations. -/
namespace M0.Runtime.Fdt

/-- Find the first non-padding word within the structure block. -/
def unpad (dt : File) (j : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel+1 =>
    let tag := word dt j
    if tag = 4 then unpad dt (j+4) fuel else some (j,tag)

variable {dt : File} {h : Header} {j stop fuel budget tag : Nat}

theorem unpad_bound (scan : unpad dt j budget = some (stop,tag)) :
    j ≤ stop ∧ stop+4 ≤ j+4*budget ∧ word dt stop = tag ∧ tag ≠ 4 := by
  induction budget generalizing j with
  | zero => cases scan
  | succ n ih =>
    simp only [unpad] at scan
    split at scan
    · obtain ⟨_,_,val,other⟩ := ih scan
      exact ⟨by omega,by omega,val,other⟩
    rename_i other
    cases scan
    exact ⟨(Nat.le_refl _),by omega,rfl,other⟩

/-- A successful walk has a next token. No bound on the spacing of
consecutive children is needed beyond the structure block itself. -/
theorem walk_token {stack : List Node} {t : PartialTree} {tree : Tree}
    (ok : walk dt h j stack t fuel = some tree) (fit : h.stop ≤ j+4*budget+3) :
    ∃ stop tag, unpad dt j budget = some (stop,tag) ∧ stop+4 ≤ h.stop := by
  induction fuel generalizing j budget with
  | zero => cases ok
  | succ n ih =>
    have room : j+4 ≤ h.stop := by
      apply Classical.byContradiction
      intro bad
      simp [walk,guard,bad] at ok
      cases ok
    cases budget with
    | zero => omega
    | succ k =>
      by_cases nop : word dt j = 4
      · have continued : walk dt h (j+4) stack t n = some tree := by
          simpa [walk,guard,room,nop] using ok
        rw [unpad,ite_eq_left nop]
        exact ih continued (by omega)
      exact ⟨j,word dt j,by rw [unpad,ite_eq_right nop],room⟩

theorem walk_unpad (scan : unpad dt j budget = some (stop,tag)) (room : stop+4 ≤ h.stop)
    (stack : List Node) (t : PartialTree) (fuel : Nat) :
    walk dt h j stack t fuel =
      walk dt h stop stack t (fuel - (stop-j)/4) := by
  induction budget generalizing j fuel with
  | zero => cases scan
  | succ n ih =>
    simp only [unpad] at scan
    split at scan
    · rename_i nop
      have le := (unpad_bound scan).1
      cases fuel with
      | zero => simp [walk]
      | succ k =>
        have enough : j+4 ≤ h.stop := by omega
        have continued := ih scan k
        rw [show k+1 - (stop-j)/4 = k - (stop-(j+4))/4 by omega]
        simpa [walk,guard,nop,enough] using continued
    cases scan
    simp

end M0.Runtime.Fdt

namespace M0.Runtime.Reloc.Family.Queries.SkipTail
variable {dt : File} {mask : Mask} {j stop limit budget : Nat} {kind : Next}

private theorem visible {start k tag : Nat} (fit : k+4 ≤ dt.size)
    (value : Fdt.word dt k = tag) (lo : start ≤ k) (hi : k ≤ stop)
    (free : mask.outside start (stop+4-start)) : Word dt mask k tag := by
  refine ⟨fit,value,?_⟩
  intro idx
  have := Mask.sub free (show k + idx.val-start < stop+4-start by omega)
  rw [Nat.add_sub_of_le (show start ≤ k + idx.val by omega)] at this
  exact this

private theorem toTail {start : Nat} (scan : Fdt.unpad dt j budget = some (stop,kind.tag))
    (fit : stop+4 ≤ dt.size) (lo : start ≤ j) (free : mask.outside start (stop+4-start)) :
    Tail dt mask j stop kind := by
  induction budget generalizing j with
  | zero => cases scan
  | succ n ih =>
    simp only [Fdt.unpad] at scan
    split at scan
    · have le := (Fdt.unpad_bound scan).1
      exact .pad (visible (by omega) (by assumption) lo (by omega) free) (ih scan (by omega))
    obtain ⟨rfl,tag⟩ := Prod.mk.inj (Option.some.inj scan)
    exact .last (visible fit tag lo (Nat.le_refl _) free)

/-- One length check and one interval check cover all token loads. -/
theorem ofBytes (fit : limit ≤ dt.size) (first : Fdt.word dt j = 4)
    (scan : Fdt.unpad dt j ((limit-j)/4) = some (stop,kind.tag))
    (free : mask.outside j (stop+4-j)) :
    Word dt mask j 4 ∧ Tail dt mask (j+4) stop kind ∧ stop+4 ≤ limit := by
  have bound := Fdt.unpad_bound scan
  have room : stop+4 ≤ limit := by omega
  refine ⟨visible (by omega) first (Nat.le_refl _) bound.1 free,?_,room⟩
  cases toTail scan (by omega) (Nat.le_refl _) free with
  | last word => exact False.elim (bound.2.2.2 (word.value.symm.trans first))
  | pad _ rest => exact rest

end M0.Runtime.Reloc.Family.Queries.SkipTail
