import M0.Certificates.Family.Queries.SkipFeature.Walk.Space

/-! The callee receives the saved BEGIN_NODE position. In parallel the
caller retains the property slice and the parent context in registers. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipEnter (load move)
open SkipTail (storeStep)

private def invokeCode := rv_sites% KA.initSnapshot [invoke,resume]

theorem dispatch (h : Ready f s j len n) (space : Space f d) :
    ∃ t, Family.step mask d invoke s = some (KA.skipNode,t) ∧ Call f t j len n := by
  cases s with
  | mk r cs =>
    let a := r |>.set 20 (.lit KA.deviceTree) |>.set 26 (.ptr f.parent) |>.set 23 (.lit f.size)
    let b := a |>.set 10 (.lit f.cur) |>.set 11 (.lit KA.deviceTree)
    let z := b |>.set 1 (.lit ((rv_pc% KA.extensionInit [140])+0x1e000)) |>.set 1 (.lit resume)
    refine ⟨⟨z,positions f cs j (len+4)⟩,?_,⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,
      rfl,rfl,rfl,h.text,h.count,rfl,h.dataPtr,h.whole,rfl,h.orig,h.dataLen,rfl,
      space.position _ _ _⟩⟩
    change Family.sites mask d invoke ⟨r,cs⟩ invokeCode = _
    unfold invokeCode
    rw [load 20 2 232 (.lit KA.deviceTree) h.stack h.saved.tree.load,
      load (r:=r.set 20 (.lit KA.deviceTree)) 26 2 240 (.ptr f.parent) h.stack h.saved.parent.load,
      load (r:=(r.set 20 (.lit KA.deviceTree)).set 26 (.ptr f.parent))
        23 2 248 (.lit f.size) h.stack h.saved.len.load,
      storeStep (r:=a) .sd 2 24 200 (.ptr (addr j)) space.ptr
        (by rw [show a.get 2 = .lit f.sp from h.stack]; rfl) h.orig,
      storeStep (r:=a) .sd 2 22 208 (.lit (addr (len+4))) space.len
        (by rw [show a.get 2 = .lit f.sp from h.stack]; rfl) h.whole,
      move (r:=a) 10 8 (.lit f.cur) h.cursor,
      move (r:=a.set 10 (.lit f.cur)) 11 20 (.lit KA.deviceTree) rfl]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
