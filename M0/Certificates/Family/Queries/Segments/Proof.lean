import M0.Certificates.Family.Queries.Segments.Spec

/-! The replacement is exact, including a failure inside the unshared
suffix. The rule may inspect concrete data but must justify every load
under the same mask and every store under the same frame permissions. -/
namespace M0.Runtime.Reloc.Family.Queries.Segments
open MachCSL

variable [Stack.Window] {h : Mask} {d : Data} (r : Rule h d)

private theorem restore (h : Mask) (d : Data) (c : Cut) (n : Nat) :
    (Family.advance h d c n).map (fun q => (q.pc,q.model)) =
      Family.run h d c.pc c.model n := by
  unfold Family.advance
  cases Family.run h d c.pc c.model n with
  | none => rfl
  | some out =>
    obtain ⟨pc,s⟩ := out
    simp only [Option.map_some,Cut.thaw]
    rfl

private theorem fit_ok {pc : PAddr} {s : Model} {k n : Nat} {q : Cut}
    (hit : r.fit pc s n = .within k q) :
    Family.run h d pc s n = Family.run h d q.pc q.model (n-k) := by
  unfold Rule.fit at hit
  split at hit <;> try contradiction
  rename_i m t seg
  split at hit <;> try contradiction
  rename_i le
  cases hit
  have eq := advance_split h d (Cut.freeze pc s) k (n-k)
  rw [Nat.add_sub_of_le le,r.sound seg,Option.bind_some] at eq
  have run := congrArg (Option.map fun c => (c.pc,c.model)) eq
  rw [restore,restore,Cut.thaw] at run
  exact run

theorem run_eq (fuel : Nat) (pc : PAddr) (s : Model) (n : Nat) :
    run r fuel pc s n = Family.run h d pc s n := by
  induction fuel generalizing pc s n with
  | zero => rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [run]
      split
      · rename_i k q hit
        exact (ih _ _ _).trans (fit_ok r hit).symm
      · rfl
      simp only [Family.run,ih]

theorem advance_eq (c : Cut) (n : Nat) : advance r c n = Family.advance h d c n := by
  unfold advance
  rw [run_eq]
  rfl

theorem push {post : Cut → Prop} {c t : Cut} {n : Nat} {xs : List (Nat × Cut)}
    (eq : advance r c n = some t) (tail : checked h d post t xs) :
    checked h d post c ((n,t)::xs) := by
  rw [advance_eq] at eq
  exact Family.push eq tail

end M0.Runtime.Reloc.Family.Queries.Segments
