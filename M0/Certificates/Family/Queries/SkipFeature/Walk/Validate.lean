import M0.Certificates.Family.Queries.SkipFeature.Walk.Scratch
import M0.Certificates.Family.Queries.SkipFeature.Walk.Arithmetic

/-! The iterator spills the name into a Rust CStr and calls as_str. Its
adapter selects the ASCII validator result and restores the caller. -/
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

open SkipTail (storeStep)
open SkipReturn (assign)
open SkipEnter (load move)
open SkipEnter.Validate (Args Success)
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def prepareStr := rv_pc% KA.extensionInit [97]
private def pop := rv_pc% KA.cstrAsStr [7]
private def code := rv_sites% KA.initSnapshot [prepareStr,checked]
private def init := rv_sites% KA.initSnapshot [KA.cstrAsStr,pop]
private def restore := rv_sites% KA.initSnapshot [pop,rv_pc% KA.cstrAsStr [15]]

private theorem enter (h : Named f s j len n) (space : Space f d) (small : j+4 < 2^32) :
    ∃ r, Family.run mask d scanned s 3 = some (KA.fromUtf8,⟨r,stash f (temp f s.cells j n)⟩) ∧
      Args ⟨r,stash f (temp f s.cells j n)⟩ f.localSP f.localSP pop (j+4) n ∧
      r.get 8 = .lit f.cur ∧ r.get 9 = .lit 1 ∧ r.get 27 = .lit 4 ∧
      r.get 22 = .lit (addr (len+4)) ∧ r.get 24 = .ptr (addr j) := by
  cases s with
  | mk r cs =>
    have pre : Family.step mask d scanned ⟨r,cs⟩ = some (prepareStr,⟨r,cs⟩) := by
      change Family.sites mask d scanned ⟨r,cs⟩ (rv_sites% KA.initSnapshot [scanned,prepareStr]) = _
      rw [nonNull 0x6a0 prepareStr h.text small]
    let a := r.set 10 (.lit f.tmp)
    let b := a |>.set 1 (.lit ((rv_pc% KA.extensionInit [100])+0x1f000)) |>.set 1 (.lit checked)
    have setup : Family.step mask d prepareStr ⟨r,cs⟩ = some (KA.cstrAsStr,⟨b,temp f cs j n⟩) := by
      change Family.sites mask d prepareStr ⟨r,cs⟩ code = _
      unfold code
      rw [storeStep .sd 2 10 472 (.ptr (addr (j+4))) space.name
          (by rw [show r.get 2 = .lit f.sp from h.stack];rfl) h.text,
        storeStep .sd 2 11 480 (.lit (addr n)) space.size
          (by rw [show r.get 2 = .lit f.sp from h.stack];rfl) h.count,
        assign (.simple (.addi 10 2 472)) 10 (.lit f.tmp) (by
          rw [Regs.core,Regs.simple,show r.get 2 = .lit f.sp from h.stack]; rfl)]
      rfl
    let g := b.set 2 (.lit f.localSP)
    let u := g |>.set 11 (.ptr (addr (j+4))) |>.set 12 (.lit (addr n))
    let z := u |>.set 10 (.lit f.localSP)
      |>.set 1 (.lit ((rv_pc% KA.cstrAsStr [5])+0x3000)) |>.set 1 (.lit pop)
    have call : Family.step mask d KA.cstrAsStr ⟨b,temp f cs j n⟩ =
        some (KA.fromUtf8,⟨z,stash f (temp f cs j n)⟩) := by
      have shifted : (b.get 2).add (.lit (-32)) = some (.lit f.localSP) := by
        rw [show b.get 2 = .lit f.sp from h.stack]; rfl
      obtain ⟨ptr,size⟩ := space.tempSlots cs j n
      change Family.sites mask d KA.cstrAsStr ⟨b,temp f cs j n⟩ init = _
      unfold init
      rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 0xfe0 (.lit f.localSP) shifted,
        storeStep (r:=g) .sd 2 1 24 (.lit checked) space.ra rfl rfl]
      change Family.sites mask d (rv_pc% KA.cstrAsStr [2]) ⟨g,stash f (temp f cs j n)⟩
        (rv_sites% KA.initSnapshot [rv_pc% KA.cstrAsStr [2],pop]) = _
      rw [load (r:=g) (a:=f.tmp) 11 10 0 (.ptr (addr (j+4))) rfl ptr.load,
        load (r:=g.set 11 (.ptr (addr (j+4)))) (a:=f.tmp) 12 10 8 (.lit (addr n)) rfl size.load,
        move (r:=u) 10 2 (.lit f.localSP) rfl]
      rfl
    refine ⟨z,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,h.cursor,h.beginTag,h.nop,h.whole,h.orig⟩
    rw [Family.run,pre,Option.bind_some,Family.run,setup,Option.bind_some,Family.run,call];rfl

private theorem finish (h : Success s t f.localSP f.localSP (f.localSP+24) (j+4) n)
    (saved : Slot t.cells (f.localSP+24) (.lit checked)) :
    ∃ r, Family.step mask d pop t = some (checked,⟨r,t.cells⟩) ∧
      r.get 2 = .lit f.sp ∧ r.get 10 = .ptr (addr (j+4)) ∧ r.get 11 = .lit (addr n) ∧
      r.get 8 = s.regs.get 8 ∧ r.get 9 = s.regs.get 9 ∧ r.get 27 = s.regs.get 27 ∧
      r.get 22 = s.regs.get 22 ∧ r.get 24 = s.regs.get 24 := by
  cases t with
  | mk r cs =>
    let a := r |>.set 10 (.lit 0) |>.set 12 (.ptr (addr (j+4))) |>.set 11 (.lit (addr n))
    let b := a |>.set 10 (.lit (-1)) |>.set 10 (.ptr (addr (j+4))) |>.set 1 (.lit checked)
    let z := b.set 2 (.lit f.sp)
    refine ⟨z,?_,rfl,rfl,rfl,h.s0,h.s1,h.s11,h.s6,h.s8⟩
    have shifted : (b.get 2).add (.lit 32) = some (.lit f.sp) := by
      rw [show b.get 2 = .lit f.localSP from h.stack,Frame.localSP,Value.add,
        BitVec.add_assoc,show (-32:PAddr)+32 = 0#64 by decide,BitVec.add_zero]
    change Family.sites mask d pop ⟨r,cs⟩ restore = _
    unfold restore
    rw [load 10 2 0 (.lit 0) h.stack (by
          change fetch d cs .ld (.lit (f.localSP+0#64)) = _
          rw [BitVec.add_zero];exact h.tag.load),
        load (r:=r.set 10 (.lit 0)) 12 2 8 (.ptr (addr (j+4))) h.stack h.ptr.load,
        load (r:=(r.set 10 (.lit 0)).set 12 (.ptr (addr (j+4)))) 11 2 16 (.lit (addr n)) h.stack h.sizeSlot.load,
        assign (.simple (.addi 10 10 0xfff)) 10 (.lit (-1)),
        assign (.simple (.and 10 10 12)) 10 (.ptr (addr (j+4))) rfl,
        load (r:=(a.set 10 (.lit (-1))).set 10 (.ptr (addr (j+4)))) 1 2 24 (.lit checked) h.stack saved.load,
        M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 32 (.lit f.sp) shifted]
    rfl

theorem validate (h : Named f s j len n) (space : Space f d) (small : j+4 < 2^32)
    (text : SkipEnter.Validate.Text mask d (j+4) n) :
    ∃ m t, Family.run mask d scanned s m = some (checked,t) ∧ Named f t j len n := by
  obtain ⟨r,pre,args,cur,tag,nop,whole,orig⟩ := enter (mask:=mask) h space small
  obtain ⟨m,t,path,ok⟩ := SkipEnter.Validate.check args space.area text
  obtain ⟨ctx,pos⟩ := space.above (n:=n) h.toOpened ok.above
  obtain ⟨z,last,sp,p,l,c,b,v,left,base⟩ :=
    finish ok (ok.above _ _ (Nat.le_refl _) (space.returnSlot _))
  refine ⟨3+m+1,⟨z,t.cells⟩,?_,⟨⟨⟨⟨sp,c.trans cur,b.trans tag,v.trans nop⟩,ctx,pos⟩,
    left.trans whole,base.trans orig⟩,p,l⟩⟩
  rw [run_split,run_split,pre,Option.bind_some,path,Option.bind_some]
  change Family.run mask d pop t 1 = _
  rw [Family.run,last];rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
