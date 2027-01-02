import M0.Certificates.Family.Queries.SkipFeature.PropertyText.Trim
import M0.Certificates.Family.Queries.SkipFeature.PropertyText.Validate

/-! A successful ASCII value can be empty, be entirely NUL padding or have
a nonzero last character after any trailing NULs. All of these cases
use the linked return paths of NodeProperty::as_str. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter.Validate (Args Success Text)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc : PAddr} {v : Value}
  {j len n k : Nat}

open SkipEnter (load)
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def pop := rv_sites% KA.initSnapshot [exitPC,setup]
private def zero := rv_sites% Blocks.extraSnapshot [emptyPC,rv_pc% KA.nodeString [63]]
private def test := rv_sites% KA.initSnapshot [loopPC,readPC]

private theorem ret {i : Early.Site} (ra : r.get 1 = .lit a)
    (hp : pc = i.pc := by kernel_rfl) (op : i.act = .core (.jalr 0 1 0) := by kernel_rfl) :
    Family.sites mask d pc ⟨r,cs⟩ [i] = some (jumpPc a,⟨r,cs⟩) := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [op];rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,op,act,Regs.core,ra]
  change some (jumpPc (a+0#64),Model.mk r cs) = _
  rw [BitVec.add_zero]

private theorem leave (empty : Bool) (h : Live f r s)
    (ptr : s.regs.get 10 = .ptr (addr j)) (size : if empty then k = 0 else s.regs.get 11 = .lit (addr k)) :
    ∃ t, Family.step mask d (if empty then emptyPC else exitPC) s = some (jumpPc f.ret,t) ∧
      Output f r t j k := by
  cases s with
  | mk q cs =>
    let a := if empty then q.set 11 (.lit 0) else q
    let b := a.set 1 (.lit f.ret)
    let t := b.set 2 (.lit f.sp)
    have sp : a.get 2 = .lit f.base := by cases empty <;> exact h.sp
    have shifted : (b.get 2).add (.lit 32) = some (.lit f.sp) := by
      rw [show b.get 2 = .lit f.base from sp,Frame.base,Value.add,
        BitVec.add_assoc,show (-32:PAddr)+32 = 0#64 by decide,BitVec.add_zero]
    refine ⟨⟨t,cs⟩,?_,?_⟩
    · cases empty with
      | false =>
        change Family.sites mask d exitPC ⟨q,cs⟩ pop = _
        unfold pop
        erw [load 1 2 24 (.lit f.ret) h.sp h.saved.load,
          M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 32 (.lit f.sp) shifted,
          ret (r:=t) (a:=f.ret) rfl]
      | true =>
        change Family.sites mask d emptyPC ⟨q,cs⟩ zero = _
        unfold zero
        erw [SkipReturn.assign (.simple (.addi 11 0 0)) 11 (.lit 0),
          load (r:=q.set 11 (.lit 0)) 1 2 24 (.lit f.ret) h.sp h.saved.load,
          M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 32 (.lit f.sp) shifted,
          ret (r:=t) (a:=f.ret) rfl]
    cases empty with
    | false =>
      exact ⟨⟨h.s0,h.s1,h.s2,h.s3,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl,ptr,size⟩
    | true =>
      change k = 0 at size
      subst k
      exact ⟨⟨h.s0,h.s1,h.s2,h.s3,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl,ptr,rfl⟩

private theorem finish (h : Loop f r s j k) (text : Text mask d j len) (bound : k ≤ len) :
    ∃ n t, Family.run mask d loopPC s n = some (jumpPc f.ret,t) ∧
      Output f r t j (trim d.text j k) := by
  induction k generalizing s with
  | zero =>
    have pre : Family.step mask d loopPC s = some (emptyPC,s) := by
      change Family.sites mask d loopPC s test = _
      unfold test
      rw [SkipEnter.Validate.branch .BEQ 14 0 0x74 0 0 emptyPC readPC h.len rfl]
      rfl
    obtain ⟨t,post,out⟩ := leave (mask:=mask) (d:=d) (k:=0) true h.toLive h.ptr rfl
    change Family.step mask d emptyPC s = _ at post
    refine ⟨2,t,?_,out⟩
    rw [Family.run,pre,Option.bind_some,Family.run,post];rfl
  | succ k ih =>
    obtain ⟨u,read,loop,width⟩ := consume h text bound
    rw [trim]
    unfold after at read
    split
    · rename_i nul
      rw [ite_eq_left nul] at read
      obtain ⟨n,t,path,out⟩ := ih loop (by omega)
      refine ⟨3+n,t,?_,out⟩
      rw [run_split,read,Option.bind_some]
      exact path
    rename_i value
    rw [ite_eq_right value] at read
    obtain ⟨t,post,out⟩ := leave (mask:=mask) (d:=d) (k:=k+1) false loop.toLive loop.ptr width
    change Family.step mask d exitPC u = _ at post
    refine ⟨3+1,t,?_,out⟩
    rw [run_split,read,Option.bind_some,Family.run,post];rfl

theorem run (h : Input f s j len) (space : Space f d) (text : Text mask d j len) :
    ∃ n t, Family.run mask d KA.nodeString s n = some (jumpPc f.ret,t) ∧
      Output f s.regs t j (trim d.text j len) := by
  obtain ⟨m,u,pre,ready⟩ := validate h space text
  obtain ⟨n,t,post,out⟩ := finish ready text (Nat.le_refl _)
  refine ⟨m+n,t,?_,out⟩
  rw [run_split,pre,Option.bind_some]
  exact post

end M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
