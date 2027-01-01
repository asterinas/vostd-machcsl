import M0.Certificates.Family.Queries.Iterator.Proof

/-! A ChildShape can end at the first skip_current_node call. Only
the header is an observation template. Even the cursor after the
subtree is derived independently from the candidate bytes. -/
namespace M0.Runtime.Reloc.Family.Queries.Iterator
open MachCSL M0.Early Pattern
open SkipEnter.Function (Tree)

set_option maxHeartbeats 4600000
set_option maxRecDepth 65536

variable {x : ChildShape} {img : Image} {dt : File} {f : Child.Frame} {s : Child.Step}

def accepts (x : ChildShape) (img : Image) (dt : File) (f : Child.Frame) (s : Child.Step) : Bool :=
  match ChildShape.inputs dt s x.offset x.span with
  | none => false
  | some p =>
    let code := x.piece f
    let initial := Piece.instantiate p (ChildShape.caller f) code.initial
    let last := Piece.instantiate p (ChildShape.caller f) code.final
    x.final.pc == KA.skipNode &&
      ISA.same (Cut.freeze KA.fdtChild initial) (Cut.freeze KA.fdtChild (Child.start f s dt)) &&
      code.accepts p (scanMask dt) (data img dt f) && decide (call dt f s last) &&
      match Tree.decode dt (scanMask dt) (limit dt) (stream dt s) true with
      | none => false
      | some (stop,depth) => decide (room dt f s stop depth)

theorem accepted (ro : SkipReturn.MaskLiteral (data img dt f)) (code : x.checked f = true)
    (ok : accepts x img dt f s = true) :
    ∃ k, Family.child img dt f {s with blocks := k} = true := by
  unfold accepts at ok
  split at ok <;> try contradiction
  rename_i p _
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pc,entry⟩,reads⟩,ready⟩,ok⟩ := ok
  have path : Family.run (scanMask dt) (data img dt f) KA.fdtChild
      (Piece.instantiate p (ChildShape.caller f) (x.piece f).initial) x.body =
      some (x.final.pc,Piece.instantiate p (ChildShape.caller f) x.final) :=
    Piece.instantiate_run (s:=x.piece f) (d:=data img dt f) (n:=x.body) (u:=Child.writable f)
      code (raw_independent _ _ _ _) reads
  have same := congrArg Cut.model (ISA.same_eq entry)
  rw [Cut.thaw,Cut.thaw] at same
  rw [same,pc] at path
  split at ok <;> try contradiction
  rename_i stop depth parsed
  exact execute ro path ready (of_decide_eq_true ok) parsed

end M0.Runtime.Reloc.Family.Queries.Iterator
