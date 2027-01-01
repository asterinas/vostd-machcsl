import M0.Certificates.Family.Queries.SkipEnter.Function.Body

/-! Composition of the two recursive call sites with the name scanner, UTF-8 validation and the cursor update. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

variable {initial : Bool}

/-- Entry into a child, all the way to its first test for a grandchild.
The third result preserves the saved registers of every suspended caller. -/
theorem descend {atPos : Nat} {enabled : Bool}
    (src : Source d dt) (ro : MaskLiteral d) (size : limit ≤ dt.size)
    (frame : Frame d sp cur) (layer : Layer d sp cur)
    (h : At s sp cur caller j (limit-j) initial) (tag : Word dt mask j 1)
    (name : Label dt mask j limit key)
    (props : SkipEnter.Properties.Items dt mask limit enabled (body j key) atPos)
    (parse : SkipEnter.Properties.Parser d dt mask (lower sp) cur caller limit enabled)
    (children : Forest dt mask limit atPos mid depth enabled) :
    ∃ n t, Family.run mask d (dispatch initial) s n = some (SkipEnter.inspect,t) ∧
      At t (lower sp) cur caller atPos (limit-atPos) true ∧
      Saved t.cells (lower sp) (parent cur caller) ∧ High s.regs t.regs ∧
      Protects s.cells t.cells (lower sp) cur := by
  obtain ⟨u,first,call⟩ := h.call src tag
  obtain ⟨n,t,last,ready,slots,high,protectedSlots⟩ := SkipEnter.opening src ro size
    (layer.frameAt frame) layer.frame layer.order layer.layout layer.area
    call.toEntry call.restored (by rw [call.cells]; exact h.pos) tag name props parse children
  refine ⟨(if initial then 3 else 2)+n,t,?_,ready,slots,call.high.trans high,?_⟩
  · rw [run_split,first,Option.bind_some]
    exact last
  rw [call.cells] at protectedSlots
  exact protectedSlots

end M0.Runtime.Reloc.Family.Queries.SkipReturn
