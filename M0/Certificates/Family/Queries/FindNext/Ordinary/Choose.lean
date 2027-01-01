import M0.Certificates.Family.Queries.FindNext.Ordinary.Divide

/-! The caller distinguishes the absence of any slice from a present
slice of a different length, then tests the saved bare-query flag. -/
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

open SkipEnter.Validate (branch writeReg)

def shorter := rv_pc% KA.nodeFind [203]
def testBytes := rv_pc% KA.nodeFind [194]
def rewind := rv_pc% KA.nodeFind [229]

structure Selected (s : Model) (w : Window) (j len size n : Nat) : Prop
    extends Returned s w j len size n where
  width : s.regs.get 24 = .lit w.key.width

private def existsCode := rv_sites% KA.snapshot [splitRet,rv_pc% KA.nodeFind [192]]
private def countCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [192],testBytes]
private def rejectCode := rv_sites% KA.snapshot [shorter,rv_pc% KA.nodeFind [207]]

private theorem present (h : Returned s w j len size n) (small : j+4 < 2^32) :
    Family.step mask d splitRet s = some (rv_pc% KA.nodeFind [192],s) := by
  have bound : (addr (j+4)).toNat < 2^32 := by rw [natEq (by omega)];exact small
  cases s with
  | mk r xs =>
    have ptr : r.get 10 = .ptr (addr (j+4)) := h.ptr
    change Family.sites mask d splitRet ⟨r,xs⟩ existsCode = _
    unfold existsCode
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d splitRet (rv_pc% KA.nodeFind [192]) ⟨r,xs⟩
      (.core (.simple (.branch .BEQ 10 0 118)))).bind _ = _
    simp only [act,Regs.core,Regs.simple,ptr,show r.get 0 = .lit 0 from rfl,Value.test,
      bound,and_true,ite_true]
    rfl

def checkPC (w : Window) (n : Nat) :=
  if w.key.width = addr n then testBytes else shorter

private theorem checkLength (h : Returned s w j len size n) :
    Family.step mask d (rv_pc% KA.nodeFind [192]) s =
      some (checkPC w n,Model.mk (s.regs.set 24 (.lit w.key.width)) s.cells) := by
  cases s with
  | mk r xs =>
    let a := r.set 24 (.lit w.key.width)
    change Family.sites mask d (rv_pc% KA.nodeFind [192]) ⟨r,xs⟩ countCode = _
    unfold countCode
    rw [load 24 2 72 (.lit w.key.width) h.stack h.info.key.width.load,
      branch (r:=a) .BNE 24 11 28 w.key.width (addr n) shorter testBytes rfl h.count]
    simp only [checkPC,bcond,bne_iff_ne]
    by_cases eq : w.key.width = addr n <;> simp [eq,a]

theorem pick (h : Returned s w j len size n) (small : j+4 < 2^32) :
    ∃ u, Family.run mask d splitRet s 2 = some (checkPC w n,u) ∧
      Selected u w j len size n ∧ u.cells = s.cells := by
  let t := Model.mk (s.regs.set 24 (.lit w.key.width)) s.cells
  refine ⟨t,?_,⟨⟨⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.info,h.flag⟩,h.ptr,h.count⟩,rfl⟩,rfl⟩
  rw [Family.run,present h small,Option.bind_some,Family.run,checkLength h]
  rfl

theorem wrongLength (h : Selected s w j len size n) :
    ∃ t, Family.step mask d shorter s = some (rewind,t) ∧ Live t w j ∧ t.cells = s.cells := by
  cases s with
  | mk r xs =>
    obtain ⟨z,flag⟩ := h.flag
    let a := r.set 10 (.lit 0)
    let b := a.set 10 (.lit 0)
    let u := b.set 13 (.lit (addr (width size)))
    have f : a.get 26 = .lit z := flag
    refine ⟨⟨u,xs⟩,?_,⟨h.stack,h.out,h.cur,h.device,h.start⟩,rfl⟩
    change Family.sites mask d shorter ⟨r,xs⟩ rejectCode = _
    unfold rejectCode
    rw [load 10 2 24 (.lit 0) h.stack h.info.plain.load,
      writeReg (r:=a) 10 (.simple (.and 10 10 26)) (.lit 0) (by
        intros;rw [Regs.core,Regs.simple,show a.get 10 = .lit 0 from rfl,f,Value.band,
          show (0:PAddr) &&& z = 0 from BitVec.zero_and]),
      load (r:=b) 13 2 32 (.lit (addr (width size))) h.stack h.info.aligned.load]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
