import M0.Certificates.Family.Queries.SkipEnter.Proof
import M0.Certificates.Family.Transport
import M0.DeviceTree.Arguments.ArgPath

/-! Append the recursive child path to an arbitrary caller prefix. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable {mask : Mask} {d : Data} {dt : File} {sp cur : PAddr} {caller : Value} {j len : Nat}

variable {key : Fdt.Name}

theorem append [Stack.Window] {c t : Cut} {m : Nat} (pre : Cut.advance d c m = some t)
    (pc : t.pc = inspect) (src : Source d dt) (tag : Word dt mask j 1)
    (name : Name dt mask (j+4) len key)
    (h : Parent t.model (sp+80) cur caller) (frm : Frame d sp)
    (ord : Order sp) (ok : SkipReturn.Layout sp cur) (pos : Position t.model.cells cur j (len+4)) :
    ∃ q, Cut.advance d c (m+(3+blocks key.length)) = some q ∧ q.pc = KA.fromUtf8 ∧
      Utf8 q.model sp cur caller (j+4) len key.length ∧
      SkipReturn.Saved q.model.cells sp (SkipReturn.parent cur caller) := by
  obtain ⟨q,path,out,saved⟩ := enter src tag name h frm ord ok pos
  have agreement : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨Cut.freeze KA.fromUtf8 q,Cut.combine pre ?_,rfl,?_⟩
  · rw [Cut.advance,pc,agreement.run_ok path,Option.map_some]
  rw [Cut.thaw]
  exact ⟨out,saved⟩

section
local instance : Stack.Window := .whole

/-- At the validation call the name is still a pointer into the original
DTB. The result buffer lies in the new child frame. -/
theorem query [Board] {img : Image} {pa : PAddr} {fw m : Nat} {high : Bool} {t : Cut}
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = inspect) (tag : Word dt mask j 1) (name : Name dt mask (j+4) len key)
    (h : Parent t.model (sp+80) cur caller) (frm : Frame (Reloc.Args.data img dt) sp)
    (ord : Order sp) (layout : SkipReturn.Layout sp cur)
    (pos : Position t.model.cells cur j (len+4)) (small : dt.size < 2^64) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart img) (m+(3+blocks key.length)) =
      some (KA.fromUtf8,t) ∧ t.regs.get 1 = afterUtf8 ∧ t.regs.get 2 = sp ∧
      t.regs.get 10 = sp+8 ∧ t.regs.get 12 = addr key.length ∧ t.regs.get 19 = addr len := by
  obtain ⟨q,path,exit,out,_⟩ := append pre pc ⟨rfl,rfl,small⟩ tag name h frm ord layout pos
  obtain ⟨e,u,trace,_,_⟩ := Reloc.Args.runTo i geom ok mapped path
  rw [exit] at trace
  refine ⟨_,trace,?_⟩
  simp only [Model.atFrame,Regs.eval_get,out.returnAt,out.stack,out.result,out.count,out.left,
    Value.eval,and_self]

end

end M0.Runtime.Reloc.Family.Queries.SkipEnter
