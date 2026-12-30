import M0.Certificates.Family.Queries.SkipProperty.String

/-! Publish the four return words, recover the callee saves and restore the caller. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {cs xs ys zs : Cells} {sp cur a : PAddr} {r : Regs}
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value}

open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def reload := rv_pc% KA.nodeProperty [90]
private def code := rv_sites% KA.snapshot [commit,rv_pc% KA.nodeProperty [96]]
private def retCode := rv_sites% KA.snapshot [reload,rv_pc% KA.nodeProperty [96]]

private theorem output (h : Result s sp dt j len) (area : Area d sp cur)
    (keep : After (pushed (advanced xs sp cur stop limit) sp) s.cells sp) :
    ∃ t, Family.step mask d commit s = some (resume,t) ∧
      Live t sp cur (.lit KA.deviceTree) ∧ Position t.cells cur stop (limit-stop) ∧
      Protected xs t.cells sp cur := by
  obtain ⟨pos,saved⟩ := area.output (dt:=dt) (j:=j) (len:=len) keep
  have restore := area.restore (dt:=dt) (j:=j) (len:=len) keep
  cases s with
  | mk r cs =>
    let a := r.set 1 (.lit resume)
    let b := a.set 8 (.lit cur)
    let c := b.set 9 (.lit KA.deviceTree)
    let e := c.set 18 (.lit 0x03000000)
    have stack : r.get 2 = .lit (frame sp) := h.stack
    have out : r.get 8 = .lit (dst sp) := h.result
    have add : (e.get 2).add (.lit 64) = some (.lit sp) := by
      change (r.get 2).add _ = _
      rw [stack,Value.add,frame,BitVec.add_assoc,show (-64:PAddr)+64 = 0 by decide,
        show sp+0 = sp from BitVec.add_zero _]
    refine ⟨⟨e.set 2 (.lit sp),Values cs sp dt j len⟩,?_,⟨⟨rfl,rfl,rfl⟩,rfl,h.bound⟩,pos,saved⟩
    change Family.sites mask d commit ⟨r,cs⟩ code = _
    unfold code
    rw [storeStep (r:=r) .sd 8 10 0 (.ptr (addr (start dt j))) area.name (by rw [out]; rfl) h.ptr,
      storeStep (r:=r) .sd 8 11 8 (.lit (addr len)) area.width (by rw [out]; rfl) h.size,
      storeStep (r:=r) .sd 8 18 16 (.ptr (addr (j+12))) area.value (by rw [out]; rfl) h.payload,
      storeStep (r:=r) .sd 8 9 24 (.lit (addr (size dt j))) area.len (by rw [out]; rfl) h.len]
    change Family.sites mask d reload ⟨r,Values cs sp dt j len⟩ retCode = _
    unfold retCode
    rw [SkipEnter.load 1 2 56 (.lit resume) stack restore.ra.load,
      SkipEnter.load (r:=a) 8 2 48 (.lit cur) stack restore.s0.load,
      SkipEnter.load (r:=b) 9 2 40 (.lit KA.deviceTree) stack restore.s1.load,
      SkipEnter.load (r:=c) 18 2 32 (.lit 0x03000000) stack restore.s2.load,
      M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 64 (.lit sp) add]
    rfl

/-- The complete success path from the property parser entry to the
actual return PC in skip_current_node. There is no read of the payload
or the padding, and no execution trace is supplied as a hypothesis. -/
theorem Valid.parse {caller : Value} (h : Valid d dt mask sp cur caller limit j stop) :
    SkipEnter.Properties.Parse mask d sp cur caller limit j stop := by
  have := h.callerEq
  subst caller
  obtain ⟨key,item⟩ := h.item
  have payload := item.payload
  have good := item.limitOk
  have small := h.src.small
  unfold used at payload
  intro s input pos
  obtain ⟨u,f,tag,eq⟩ := beginParse input pos h.area h.src item.tag (by omega) (by omega)
  obtain ⟨v,g,str,eq'⟩ := decode tag eq h.src h.area item
  obtain ⟨m,w,i,result,keep⟩ := getString str h.src h.desc h.area item h.ro h.buffer
  rw [eq'] at keep
  obtain ⟨t,k,live,final,held⟩ := output (mask:=mask) result h.area keep
  refine ⟨3+(3+(m+1)),t,?_,live,final,held⟩
  rw [run_split,f,Option.bind_some,run_split,g,Option.bind_some,run_split,i,Option.bind_some]
  change Family.run mask d commit w 1 = _
  rw [Family.run,k,Option.bind_some]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
