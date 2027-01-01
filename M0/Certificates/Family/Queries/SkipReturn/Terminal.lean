import M0.Certificates.Family.Queries.SkipReturn.Protect

/-! Base cases for structural recursion over child lists. Both tests use the same epilogue. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

variable {initial : Bool}

theorem At.returned (h : At s sp cur caller j len false) : Returned d s sp cur j len :=
  ⟨h.stack,h.cursor,h.left,(h.ready rfl).child,h.pos.ptr.load⟩

/-- The first child initializes the guard register. Later siblings
reuse it and enter one block later in the same call sequence. -/
theorem At.call (src : Source d dt) (h : At s sp cur caller j len initial)
    (tag : Word dt mask j 1) :
    ∃ u, Family.run mask d (dispatch initial) s (if initial then 3 else 2) =
      some (KA.skipNode,u) ∧ SkipEnter.Call s u (lower sp+80) cur caller := by
  rw [lower_add]
  cases initial
  · exact again src h.returned (h.ready rfl) tag
  exact SkipEnter.child src h.toParent h.pos.ptr.load tag

private theorem immediate (src : Source d dt) (frame : Frame d sp cur)
    (ok : Layout sp cur) (slots : Saved s.cells sp c)
    (h : At s sp cur caller j (limit-j) true) (word : Word dt mask j 2) (room : j+4 ≤ limit) :
    ∃ t, Family.run mask d SkipEnter.inspect s 4 = some (jumpPc c.ra,t) ∧
      Output t sp cur c (j+4) (limit-j-4) ∧ High s.regs t.regs ∧ Protects s.cells t.cells sp cur := by
  obtain ⟨u,step,ready,cell⟩ := SkipEnter.empty src h.toParent h.pos.ptr.load h.left word
  have live : Saved u.cells sp c := by rw [cell]; exact slots
  obtain ⟨v,path,post,high,mem⟩ := direct src frame ok live ready word (by omega)
  refine ⟨v,?_,post,(High.step step (by kernel_rfl)).trans high,?_⟩
  · rw [Family.run,step,Option.bind_some]
    exact path
  rw [mem,cell]
  exact Protects.write

private theorem padding (src : Source d dt) (frame : Frame d sp cur)
    (ok : Layout sp cur) (slots : Saved s.cells sp c)
    (h : At s sp cur caller j (limit-j) true) (word : Word dt mask j 4)
    (tail : Tail dt mask (j+4) stop .endNode) (room : stop+4 ≤ limit)
    (small : limit < 2^63) :
    ∃ t, Family.run mask d SkipEnter.inspect s (SkipTail.blocks j stop+1) =
        some (jumpPc c.ra,t) ∧
      Output t sp cur c (stop+4) (limit-stop-4) ∧ High s.regs t.regs ∧ Protects s.cells t.cells sp cur := by
  obtain ⟨u,step,ready,cell⟩ := SkipEnter.padding src h.toParent h.pos.ptr.load h.left word
  obtain ⟨v,path,last,high,mem⟩ := SkipTail.padded src frame ready tail room small
  rw [cell] at mem
  have live : Saved v.cells sp c := by rw [mem]; exact (slots.save ok).write ok
  obtain ⟨w,ret,restored,kept⟩ := pop (d := d) (mask := mask) last.stack live
  have same := (High.step step (by kernel_rfl)).trans high
  refine ⟨w,?_,?_,same.trans (High.step ret (by kernel_rfl)),?_⟩
  · rw [run_split]
    have route : Family.run mask d SkipEnter.inspect s (SkipTail.blocks j stop) =
        some (restore,v) := by
      rw [SkipTail.blocks,Family.run,step,Option.bind_some]
      exact path
    rw [route,Option.bind_some,Family.run,ret,Option.bind_some,Family.run]
  · refine ⟨restored,?_,?_⟩ <;> rw [kept,mem]
    · exact (updated frame ok).1
    exact (updated frame ok).2
  rw [kept,mem]
  exact Protects.save.trans Protects.write

/-- Both dispatch sites close the same range, regardless of how many
children or padding words precede the final END_NODE. -/
theorem terminal (src : Source d dt) (frame : Frame d sp cur)
    (ok : Layout sp cur) (slots : Saved s.cells sp c)
    (h : At s sp cur caller j (limit-j) initial) (tail : Tail dt mask j stop .endNode)
    (room : stop+4 ≤ limit) (small : limit < 2^63) :
    ∃ t, Family.run mask d (dispatch initial) s (cost j stop) = some (jumpPc c.ra,t) ∧
      Output t sp cur c (stop+4) (limit-stop-4) ∧ High s.regs t.regs ∧ Protects s.cells t.cells sp cur := by
  cases initial
  · obtain ⟨u,path,post,high,mem⟩ := exit src frame ok slots h.returned tail room small
    refine ⟨u,path,post,high,?_⟩
    rw [mem,previous]
    split
    · exact Protects.write
    exact Protects.save.trans Protects.write
  cases tail with
  | last word =>
    rw [cost,ite_eq_left rfl]
    exact immediate src frame ok slots h word room
  | pad word rest =>
    have ne : j ≠ stop := by have := rest.ends.1; omega
    rw [cost,ite_eq_right ne]
    exact padding src frame ok slots h word rest room small

end M0.Runtime.Reloc.Family.Queries.SkipReturn
