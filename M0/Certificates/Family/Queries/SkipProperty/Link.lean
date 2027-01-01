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
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value} {abi : ABI}

open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def reload := rv_pc% KA.nodeProperty [90]
private def code := rv_sites% KA.snapshot [commit,rv_pc% KA.nodeProperty [96]]
private def retCode := rv_sites% KA.snapshot [reload,rv_pc% KA.nodeProperty [96]]

private theorem output (h : Result s sp abi dt j len) (area : Area d sp cur abi)
    (keep : After (pushed (advanced xs sp cur abi stop limit) sp) s.cells sp) :
    ∃ t, Family.step mask d commit s = some (jumpPc abi.ra,t) ∧
      Return t sp abi ∧ Position t.cells cur stop (limit-stop) ∧
      Fields t.cells abi dt j len ∧ Safe xs t.cells sp cur abi := by
  obtain ⟨pos,saved⟩ := area.output (dt:=dt) (j:=j) (len:=len) keep
  have restore := area.restore (dt:=dt) (j:=j) (len:=len) keep
  cases s with
  | mk r cs =>
    let a := r.set 1 (.lit abi.ra)
    let b := a.set 8 abi.s0
    let c := b.set 9 abi.s1
    let e := c.set 18 abi.s2
    have stack : r.get 2 = .lit (frame sp) := h.stack
    have out : r.get 8 = .lit (abi.out) := h.result
    have add : (e.get 2).add (.lit 64) = some (.lit sp) := by
      change (r.get 2).add _ = _
      rw [stack,Value.add,frame,BitVec.add_assoc,show (-64:PAddr)+64 = 0 by decide,
        show sp+0 = sp from BitVec.add_zero _]
    refine ⟨⟨e.set 2 (.lit sp),Values cs abi dt j len⟩,?_,⟨rfl,rfl,rfl,rfl,rfl,h.bound⟩,pos,area.fields,saved⟩
    change Family.sites mask d commit ⟨r,cs⟩ code = _
    unfold code
    rw [storeStep (r:=r) .sd 8 10 0 (.ptr (addr (start dt j))) area.name (by rw [out]; rfl) h.ptr,
      storeStep (r:=r) .sd 8 11 8 (.lit (addr len)) area.width (by rw [out]; rfl) h.size,
      storeStep (r:=r) .sd 8 18 16 (.ptr (addr (j+12))) area.value (by rw [out]; rfl) h.payload,
      storeStep (r:=r) .sd 8 9 24 (.lit (addr (size dt j))) area.len (by rw [out]; rfl) h.len]
    change Family.sites mask d reload ⟨r,Values cs abi dt j len⟩ retCode = _
    unfold retCode
    rw [SkipEnter.load 1 2 56 (.lit abi.ra) stack restore.ra.load,
      SkipEnter.load (r:=a) 8 2 48 abi.s0 stack restore.s0.load,
      SkipEnter.load (r:=b) 9 2 40 abi.s1 stack restore.s1.load,
      SkipEnter.load (r:=c) 18 2 32 abi.s2 stack restore.s2.load,
      M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 64 (.lit sp) add]
    change some (jumpPc (abi.ra+0),Model.mk (e.set 2 (.lit sp)) (Values cs abi dt j len)) = _
    rw [show abi.ra+0 = abi.ra from BitVec.add_zero _]

/-- The successful parse returns both borrowed slices, advances the stream
by the padded payload length and restores the caller's register values.
Neither the payload bytes nor the padding bytes need to be inspected. -/
theorem parse (src : Source d dt)
    (ro : Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask)
    (desc : Descriptor d dt) (area : Area d sp cur abi)
    (buffer : SkipEnter.Validate.Buffer d (str sp) (str sp) (str sp+24))
    (item : Record dt mask limit j stop key) (input : Call s sp cur abi)
    (pos : Position s.cells cur j (limit-j)) :
    ∃ n t, Family.run mask d KA.nodeProperty s n = some (jumpPc abi.ra,t) ∧
      Return t sp abi ∧ Position t.cells cur stop (limit-stop) ∧
      Fields t.cells abi dt j key.length ∧ High s.regs t.regs ∧ Safe s.cells t.cells sp cur abi := by
  have payload := item.payload
  have good := item.limitOk
  have small := src.small
  unfold used at payload
  obtain ⟨u,f,tag,head,eq⟩ := beginParse input pos area src item.tag (by omega) (by omega)
  obtain ⟨v,g,str,body,eq'⟩ := decode tag eq src area item
  obtain ⟨m,w,i,result,text,keep⟩ := getString str src desc area item ro buffer
  rw [eq'] at keep
  obtain ⟨t,k,live,final,fields,held⟩ := output (mask:=mask) result area keep
  have regs := ((head.trans body).trans text).trans (High.step k (by kernel_rfl))
  refine ⟨3+(3+(m+1)),t,?_,live,final,fields,regs,held⟩
  rw [run_split,f,Option.bind_some,run_split,g,Option.bind_some,run_split,i,Option.bind_some]
  change Family.run mask d commit w 1 = _
  rw [Family.run,k,Option.bind_some]
  rfl

/-- Specialize the same parser to the skip_current_node loop. -/
theorem Valid.parse {caller : Value} (h : Valid d dt mask sp cur caller limit j stop) :
    SkipEnter.Properties.Parse mask d sp cur caller limit j stop := by
  have := h.callerEq
  subst caller
  obtain ⟨key,item⟩ := h.item
  intro s input pos
  have args : Call s sp cur (nested sp cur) :=
    ⟨⟨input.stack,input.ret,input.cursor,input.arg,input.prop,input.bound⟩,
      input.dst,input.cursorArg,input.callerArg⟩
  obtain ⟨n,t,run,out,final,_,regs,keep⟩ := SkipProperty.parse h.src h.ro h.desc h.area h.buffer item args pos
  rw [Ascii.jump_eq (show (nested sp cur).ra.toNat % 2 = 0 by change SkipEnter.Properties.resume.toNat % 2 = 0; decide +kernel)] at run
  refine ⟨n,t,run,⟨⟨out.stack,out.s0,out.s1⟩,out.s2,out.bound⟩,final,regs,?_⟩
  intro a v bound
  apply keep
  change offset (sp+8+32) ≤ _
  rw [BitVec.add_assoc]
  exact bound

end M0.Runtime.Reloc.Family.Queries.SkipProperty
