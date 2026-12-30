import M0.Certificates.Checks.SkipShape.Spec

/-! Extend the small checked call to a caller with an independent
descriptor and arbitrary surviving facts in the same stack window. -/
namespace M0.Runtime.Reloc.Pattern.SkipShape
open MachCSL Family Family.Queries

theorem allows {x : SkipShape} {d : Data} (permit : x.permitted d = true) :
    Frame.Allows d x.writes := by
  intro j hit
  obtain ⟨a,mem,ok⟩ := List.any_eq_true.mp hit
  have := of_decide_eq_true ok
  have test := List.all_eq_true.mp (List.all_eq_true.mp permit a mem)
    (j-a.pos) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le this.1] using test

theorem applyAt_ok [Stack.Window] {x : SkipShape} {dt : File} {h : Mask}
    {d : Data} {c t : Cut} (code : x.checked = true) (fixed : Independent d)
    (hit : x.applyAt dt h d c = some t) :
    Family.advance h d c x.blocks = some t := by
  obtain ⟨p,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨σ,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i ok
  cases hit
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨entry,permit⟩,cover⟩,obs⟩ := ok
  rw [ISA.same_eq entry]
  exact Piece.attach_run (s := x.piece) code (fixed σ) (allows permit) cover obs

end M0.Runtime.Reloc.Pattern.SkipShape
