import M0.Certificates.Family.Queries.SkipEnter.Utf8
import M0.Certificates.Family.Queries.SkipEnter.Memory
import M0.Certificates.Family.Queries.SkipEnter.Dispatch

/-! Enter an arbitrary child. The child saves its own caller frame,
checks the opening tag and passes its NUL-delimited name to from_utf8.
The first child and later siblings differ only in the path to the call. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

variable {key : Fdt.Name}

def blocks (size : Nat) := 2 + (2+(2*size+1)) + 1

theorem nameCall (src : Source d dt) (tag : Word dt mask j 1)
    (name : Name dt mask (j+4) len key)
    (entry : Entry s (sp+80) cur caller) (frm : Frame d sp)
    (ok : SkipReturn.Layout sp cur) (pos : Position s.cells cur j (len+4)) :
    ∃ t, Family.run mask d KA.skipNode s (blocks key.length) = some (KA.fromUtf8,t) ∧
      Utf8 t sp cur caller (j+4) len key.length ∧ High s.regs t.regs ∧ t.cells = tagged (saved s.cells sp s.regs) sp := by
  have stream := stream (d := d) (r := s.regs) pos ok
  have inside := name.within
  have small := src.small
  obtain ⟨u,one,stack,cursor,left,arg,same⟩ := push (mask := mask) frm entry stream.left
    (by omega) (by omega)
  obtain ⟨v,two,parent,cnt,ptr,cells⟩ := decode src tag frm stack cursor arg (by rw [same];exact stream.ptr)
  obtain ⟨w,body,done,high,eq⟩ := scan src parent (cnt.trans left) ptr name
  obtain ⟨t,last,out,kept⟩ := invoke (mask := mask) (d := d) done
  have first := (High.step one (by kernel_rfl)).trans (High.step two (by kernel_rfl))
  refine ⟨t,?_,out,(first.trans high).trans (High.step last (by kernel_rfl)),
    by rw [kept,eq,cells,same]⟩
  rw [blocks,run_split,run_split,Family.run,one,Option.bind_some,Family.run,two,Option.bind_some,
    Family.run,Option.bind_some,body,Option.bind_some,Family.run,last,Option.bind_some,Family.run]

theorem enter (src : Source d dt) (tag : Word dt mask j 1)
    (name : Name dt mask (j+4) len key)
    (h : Parent s (sp+80) cur caller) (frm : Frame d sp)
    (ord : Order sp) (ok : SkipReturn.Layout sp cur) (pos : Position s.cells cur j (len+4)) :
    ∃ t, Family.run mask d inspect s (3 + blocks key.length) = some (KA.fromUtf8,t) ∧
      Utf8 t sp cur caller (j+4) len key.length ∧
      SkipReturn.Saved t.cells sp (SkipReturn.parent cur caller) := by
  obtain ⟨u,pre,call⟩ := child src h pos.ptr.load tag
  obtain ⟨t,body,out,_,cells⟩ := nameCall src tag name call.toEntry frm ok (by rw [call.cells];exact pos)
  refine ⟨t,?_,out,by rw [cells]; exact savedParent call frm ord ok⟩
  rw [run_split,pre,Option.bind_some]
  exact body

end M0.Runtime.Reloc.Family.Queries.SkipEnter
