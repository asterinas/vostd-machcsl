import M0.Certificates.Checks.ChildShape.Spec

/-! Use one symbolic execution of the iterator body for any linked
return address. The actual last block and the entire returned record
are checked again for the current caller and file. -/
namespace M0.Runtime.Reloc.Pattern.ChildShape
open MachCSL M0.Early Family Family.Queries

theorem instantiate {img : Image} {dt : File} {f : Child.Frame} {s : Child.Step} {x : ChildShape}
    (code : x.checked f = true) (ok : x.fits img dt f s = true) :
    Family.child img dt f s = true := by
  unfold fits at ok
  split at ok <;> try contradiction
  rename_i p _
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨count,entry⟩,reads⟩,ret⟩ := ok
  let d := raw dt (roBytes img) (Child.writable f)
  have path : Family.run (scanMask dt) d KA.fdtChild (Piece.instantiate p (caller f) (x.piece f).initial)
      x.body = some (x.final.pc,Piece.instantiate p (caller f) x.final) :=
    Piece.instantiate_run (s := x.piece f) (d := d) (n := x.body) (u := Child.writable f)
      code (raw_independent _ _ _ _) reads
  have same := congrArg Cut.model (ISA.same_eq entry)
  rw [Cut.thaw,Cut.thaw] at same
  rw [same] at path
  rw [Family.child,count,blocks,run_split]
  change (match (Family.run (scanMask dt) d KA.fdtChild (Child.start f s dt) x.body).bind
    (fun q => Family.run (scanMask dt) d q.1 q.2 1) with
    | none => false
    | some (pc,t) => pc == f.ret && decide (Child.Answer f s dt t)) = true
  rw [path,Option.bind_some]
  exact ret

end M0.Runtime.Reloc.Pattern.ChildShape
