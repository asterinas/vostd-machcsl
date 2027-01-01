import M0.Certificates.Family.Queries.SkipProperty.Search
import M0.Certificates.Family.Queries.SkipEnter.Validate.Link
import M0.DeviceTree.Ascii.Pop

/-! Connect the NUL scan, UTF-8 validator and the successful return from str_at_offset. -/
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

private def pop := rv_pc% KA.strAtOffset [35]
private def checkCode := rv_sites% KA.snapshot [validName,pop]
private def popCode := rv_sites% KA.snapshot [pop,rv_pc% KA.strAtOffset [40]]

structure Result (s : Model) (sp : PAddr) (abi : ABI) (dt : File) (j bytes : Nat) : Prop extends Preserved s abi dt j where
  stack : s.regs.get 2 = .lit (frame sp)
  ptr : s.regs.get 10 = .ptr (addr (start dt j))
  size : s.regs.get 11 = .lit (addr bytes)

private theorem finish (h : Preserved s abi dt j)
    (ok : SkipEnter.Validate.Success s t (str sp) (str sp) (str sp+24) (start dt j) len)
    (link : Slot s.cells (str sp+24) (.lit commit)) :
    ∃ u, Family.run mask d validName t 2 = some (commit,u) ∧
      Result u sp abi dt j len ∧ High t.regs u.regs ∧ u.cells = t.cells := by
  have ra := ok.above _ _ (Nat.le_refl _) link
  cases t with
  | mk r cs =>
    let a := r.set 10 (.lit 0)
    let b := a.set 10 (.ptr (addr (start dt j)))
    let c := b.set 11 (.lit (addr len))
    let e := c.set 1 (.lit commit)
    have stack : r.get 2 = .lit (str sp) := ok.stack
    have add : (e.get 2).add (.lit 32) = some (.lit (frame sp)) := by
      change (r.get 2).add _ = _
      rw [stack,Value.add,str,BitVec.add_assoc,show (-32:PAddr)+32 = 0 by decide,
        show frame sp+0 = frame sp from BitVec.add_zero _]
    have tag : Slot cs (str sp+0) (.lit 0) := by
      rw [show str sp+0 = str sp from BitVec.add_zero _]
      exact ok.tag
    refine ⟨⟨e.set 2 (.lit (frame sp)),cs⟩,?_,⟨⟨ok.s0.trans h.result,ok.s1.trans h.len,
      ok.s2.trans h.payload,ok.s3.trans h.bound⟩,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    have first : Family.step mask d validName ⟨r,cs⟩ = some (pop,⟨a,cs⟩) := by
      change Family.sites mask d validName ⟨r,cs⟩ checkCode = _
      unfold checkCode
      rw [SkipEnter.load 10 2 0 (.lit 0) stack tag.load]
      rfl
    have second : Family.step mask d pop ⟨a,cs⟩ = some (commit,⟨e.set 2 (.lit (frame sp)),cs⟩) := by
      change Family.sites mask d pop ⟨a,cs⟩ popCode = _
      unfold popCode
      rw [SkipEnter.load (r:=a) 10 2 8 (.ptr (addr (start dt j))) stack ok.ptr.load,
        SkipEnter.load (r:=b) 11 2 16 (.lit (addr len)) stack ok.sizeSlot.load,
        SkipEnter.load (r:=c) 1 2 24 (.lit commit) stack ra.load,
        M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 32 (.lit (frame sp)) add]
      rfl
    rw [Family.run,first,Option.bind_some,Family.run,second,Option.bind_some]
    rfl

omit [Stack.Window] in
theorem Record.text (item : Record dt mask limit j stop key) (src : Source d dt)
    (ro : Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask) :
    SkipEnter.Validate.Text mask d (start dt j) key.length := by
  have room := item.within
  have small := src.small
  have inside := item.inside
  refine ⟨by rw [src.size]; omega,by rw [src.size]; exact small,?_,?_,fun _ => ro⟩
  · intro i hi
    rw [src.text]
    exact item.ascii ⟨i,hi⟩
  have shrink {p : Hole} (h : p.outside (start dt j) (key.length+1)) :
      p.outside (start dt j) key.length := by
    unfold Hole.outside at *
    omega
  exact ⟨shrink item.span.1,fun p hp => shrink (item.span.2 p hp)⟩

theorem getString (h : AtString s sp abi dt j) (src : Source d dt) (desc : Descriptor d dt)
    (area : Area d sp cur abi) (item : Record dt mask limit j stop key)
    (ro : Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask)
    (buffer : SkipEnter.Validate.Buffer d (str sp) (str sp) (str sp+24)) :
    ∃ n t, Family.run mask d KA.strAtOffset s n = some (commit,t) ∧
      Result t sp abi dt j key.length ∧ High s.regs t.regs ∧ After (pushed s.cells sp) t.cells sp := by
  obtain ⟨n,u,f,kept,args,first,eq⟩ := scan h src desc area item
  obtain ⟨m,v,g,ok⟩ := SkipEnter.Validate.check args buffer (item.text src ro)
  rw [Ascii.jump_eq (by decide +kernel)] at g
  have link : Slot u.cells (str sp+24) (.lit commit) := by rw [eq]; exact area.linkLive
  obtain ⟨t,i,out,last,eq'⟩ := finish (mask:=mask) (d:=d) kept ok link
  have middle : High u.regs v.regs := ⟨ok.s4,ok.s5,ok.s6,ok.s7,ok.s8,ok.s9,ok.s10,ok.s11⟩
  refine ⟨n+(m+2),t,?_,out,(first.trans middle).trans last,?_⟩
  · rw [run_split,f,Option.bind_some,run_split,g,Option.bind_some]
    exact i
  rw [eq',←eq]
  exact ok.above

end M0.Runtime.Reloc.Family.Queries.SkipProperty
