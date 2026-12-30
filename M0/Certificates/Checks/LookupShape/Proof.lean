import M0.Certificates.Checks.LookupShape.Spec

/-! Reconstruct a masked trace from a checked search and observations. -/
namespace M0.Runtime.Reloc.Pattern.LookupShape
open MachCSL Family Family.Queries
variable [Stack.Window]

theorem trace {x : LookupShape} {params : Option Params} {h : Mask} {d : Data}
    {start : Cut} {post : Cut → Prop} [∀ t, Decidable (post t)]
    (code : x.checked d.writable = true)
    (ok : x.fits params h d start post = true) :
    Family.Trace h d post start x.blocks := by
  unfold fits at ok
  split at ok <;> try contradiction
  rename_i p
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨entry,obs⟩,answer⟩ := ok
  have exec := Piece.correct (s := x.piece) (n := x.blocks) code obs
  rw [ISA.same_eq entry] at exec
  refine ⟨[(x.blocks,x.piece.final.cut p)],by simp,exec,?_,answer⟩
  simp only [Family.advance,ISA.Snapshot.cut,Cut.thaw,Family.run,Option.map_some]
  rfl

end M0.Runtime.Reloc.Pattern.LookupShape
