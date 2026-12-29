/-! A cursor visits two candidates in order and filters empty ones.
This suffix rule is independent of the memory intervals or the
registers representing the two candidates. -/
namespace M0.Runtime.Metadata.Scan

def Follows {α : Type} (step : α → Option α) (ys : List α) : Prop :=
  ∀ ⦃x xs⦄, (x::xs) <:+ ys → step x = xs.head?

namespace Follows
variable {α : Type} {step : α → Option α} {xs : List α}

theorem nil (step : α → Option α) : Follows step [] := by
  intro x ys suf
  have := suf.length_le
  simp at this

theorem cons {x : α} (first : step x = xs.head?) (rest : Follows step xs) :
    Follows step (x::xs) := by
  intro i ys suf
  rcases List.suffix_cons_iff.mp suf with eq | tail
  · cases eq; exact first
  exact rest tail

theorem pair (test : α → Bool) (a b : α)
    (first : step a = if test b then some b else xs.head?)
    (last : step b = xs.head?) (rest : Follows step xs) :
    Follows step ([a,b].filter test ++ xs) := by
  have right : Follows step ([b].filter test ++ xs) := by
    rw [List.filter_cons,List.filter_nil]
    split
    · exact cons last rest
    exact rest
  rw [List.filter_cons]
  split
  · apply cons _ right
    rw [first,List.filter_cons,List.filter_nil]
    split <;> rfl
  exact right

end Follows
end M0.Runtime.Metadata.Scan
