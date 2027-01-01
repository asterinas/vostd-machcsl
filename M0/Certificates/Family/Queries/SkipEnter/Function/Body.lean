import M0.Certificates.Family.Queries.SkipEnter.Properties.Levels
import M0.Certificates.Family.Queries.SkipEnter.Validate.Link
import M0.Certificates.Family.Queries.SkipReturn.Terminal

/-! Open a node at the real entry of skip_current_node.
The direct caller and recursive invocations share this proof. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word)
open SkipReturn (MaskLiteral Label Forest At Saved Protects body)

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File} {s : Model} {sp cur : PAddr}
  {caller : Value} {c : SkipReturn.Caller} {j limit mid depth : Nat} {key : Fdt.Name}

theorem opening {enabled : Bool} {atPos : Nat} (src : Source d dt) (ro : MaskLiteral d) (size : limit ≤ dt.size)
    (frame : SkipTail.Frame d sp cur) (frm : Frame d sp) (order : Order sp)
    (layout : SkipReturn.Layout sp cur) (area : Validate.Area d sp)
    (args : Entry s (sp+80) cur caller) (regs : SkipReturn.Restored s sp c)
    (pos : Position s.cells cur j (limit-j)) (tag : Word dt mask j 1)
    (name : Label dt mask j limit key) (props : Properties.Items dt mask limit enabled (body j key) atPos)
    (parse : Properties.Parser d dt mask sp cur caller limit enabled)
    (children : Forest dt mask limit atPos mid depth enabled) :
    ∃ n t, Family.run mask d KA.skipNode s n = some (inspect,t) ∧
      At t sp cur caller atPos (limit-atPos) true ∧
      Saved t.cells sp c ∧ High s.regs t.regs ∧ Protects s.cells t.cells sp cur := by
  have room : body j key+4 ≤ limit := by have := children.bounds;have := props.bound;omega
  have spare : j+4 ≤ limit := by unfold body at room; omega
  rw [show limit-j = limit-(j+4)+4 by omega] at pos
  obtain ⟨v,pre,live,slots,head,kept⟩ := Validate.startAt src tag (name.name room size)
    args regs frm order layout pos area
  obtain ⟨n,w,check,input,valid,above⟩ := Validate.validate live area (name.text src ro room size)
  obtain ⟨k,word,kind⟩ := children.first
  have small := src.small
  obtain ⟨u,advance,parent,count,stream,nameRegs,cells⟩ := SkipReturn.nameAdvance (mask := mask) frame layout
    input (by unfold body at room;omega) (by omega)
  have length : limit-(j+4)-Fdt.align4 (key.length+1) = limit-body j key := by
    unfold body;omega
  rw [length] at count stream
  obtain ⟨m,t,last,done,cursor,left,tailRegs,retained⟩ := props.run src parse (by omega)
    (by have := children.bounds;omega) word kind parent stream count
  have high := ((head.trans valid).trans nameRegs).trans tailRegs
  refine ⟨(blocks key.length+n)+(3+m),t,?_,⟨done,cursor,left,fun h => by contradiction⟩,?_,high,?_⟩
  · rw [run_split,run_split,pre,Option.bind_some,check,Option.bind_some,run_split,
      advance,Option.bind_some]
    exact last
  · apply retained.saved order layout
    rw [cells]
    exact (above.saved order slots).save layout
  apply Protects.trans _ (retained.outer order)
  rw [cells]
  exact ((Protects.ofKeeps kept).trans (Protects.ofKeeps (above.keeps order))).trans Protects.save

end M0.Runtime.Reloc.Family.Queries.SkipEnter
