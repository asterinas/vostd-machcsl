import M0.Certificates.Family.Queries.FindNext.Ordinary.Mark

/-! The delimiter comparison succeeded. Save the new iterator offset and
return the prefix, with the old node pointer and the length before '@'. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open SkipEnter.Validate (writeReg)
private def retCode := rv_sites% KA.snapshot [markRet,rv_pc% KA.splitNext [68]]
private def code := rv_sites% KA.snapshot [rv_pc% KA.splitNext [68],rv_pc% KA.splitNext [73]]

private theorem passed (ret : s.regs.get 10 = .lit 0) :
    Family.step mask d markRet s =
      some (rv_pc% KA.splitNext [68],⟨s.regs.set 10 (.lit 0),s.cells⟩) := by
  cases s with
  | mk u xs =>
    change Family.sites mask d markRet ⟨u,xs⟩ retCode = _
    unfold retCode
    rw [alu 10 (.addiw 10 0) (.lit 0) (sext ret)]
    rfl

private theorem prefixSlice (h : Test s r w j size k) (area : Area d w) :
    ∃ t, Family.step mask d (rv_pc% KA.splitNext [68]) s =
      some (release,t) ∧ Done t r w j k ∧ Still w s.cells t.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 10 (.lit 0)
    let b := a.set 11 (.lit (addr k))
    let t := b.set 10 (.ptr (addr (j+4)))
    let ys := (Cell.mk (offset (bp w+160)) 8 (.lit (addr (k+1)))).put xs
    have iter : a.get 8 = .lit (bp w+160) := h.iter
    have idx : a.get 26 = .lit (addr k) := h.split
    have ptr : b.get 20 = .ptr (addr (j+4)) := h.ptr
    obtain ⟨save,keep⟩ := putAt (q:=bp w+160) (bytes:=8) (x:=.lit (addr (k+1))) area h.holds.kept
      (by rw [area.atOff 160]) (by rw [area.atOff 160];omega)
    refine ⟨⟨t,ys⟩,?_,⟨h.stack,rfl,rfl,save⟩,keep⟩
    change Family.sites mask d (rv_pc% KA.splitNext [68]) ⟨u,xs⟩ code = _
    unfold code
    rw [load 10 8 0 (.lit 0) h.iter (metaWord area h.holds.slots 0 20 _),
      storeStep .sd 8 22 0 (.lit (addr (k+1))) (area.word 20) (vaIter iter 0 160) h.pos,
      writeReg 11 (.simple (.sub 11 26 10)) (.lit (addr k)) (r:=a) (by
        intros
        rw [Regs.core,Regs.simple,idx,show a.get 10 = .lit 0 from rfl,Value.sub,
          show addr k-0 = addr k from BitVec.sub_zero _]),
      writeReg 10 (.simple (.add 10 10 20)) (.ptr (addr (j+4))) (r:=b) (by
        intros
        rw [Regs.core,Regs.simple,ptr,show b.get 10 = .lit 0 from rfl,Value.add,
          show (0:PAddr)+addr (j+4) = addr (j+4) from BitVec.zero_add _])]
    rfl

theorem unit (h : Located s r w j size (some k)) (space : Space d w)
    (name : SkipEnter.Validate.Text mask d (j+4) size)
    (lt : k < size) (eq : d.text (j+4+k) = 64) :
    ∃ t, Family.run mask d (atMarker (some k)) s 8 = some (release,t) ∧
      Done t r w j k ∧ Still w s.cells t.cells := by
  have full := name.inside
  have small := name.small
  obtain ⟨a,pre,ok,keep⟩ := advanceMark (mask:=mask) h space.toArea lt (by omega)
  obtain ⟨b,start,test,args,cells⟩ := verifyMark (mask:=mask) (d:=d) ok
  obtain ⟨c,check,hit,ret,same⟩ := sameMark test args space name lt eq
  let u := Model.mk (c.regs.set 10 (.lit 0)) c.cells
  have more : Test u r w j size k :=
    ⟨⟨hit.stack,hit.iter,hit.width,hit.text,hit.ptr,hit.pos,hit.holds⟩,hit.split⟩
  obtain ⟨t,back,out,stable⟩ := prefixSlice (mask:=mask) more space.toArea
  refine ⟨t,?_,out,keep.trans ?_⟩
  · change Family.run mask d (rv_pc% KA.splitNext [53]) s (4+2+1+1) = _
    rw [Family.run,pre,Option.bind_some,Family.run,start,Option.bind_some,run_split,check,
      Option.bind_some,Family.run,passed ret,Option.bind_some]
    change Family.run mask d (rv_pc% KA.splitNext [68]) u 1 = _
    rw [Family.run,back];rfl
  change Still w c.cells t.cells at stable
  rwa [same,cells] at stable

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
