import M0.Certificates.Family.Queries.FindNext.Ordinary.Update

/-! When split::next sees '@', the position moves immediately after the
first occurrence. Both bounds checks use the actual name length. -/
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

structure Found (s : Model) (r : Regs) (w : Window) (j size k : Nat) : Prop where
  stack : s.regs.get 2 = .lit (base w)
  iter : s.regs.get 8 = .lit (bp w+160)
  width : s.regs.get 9 = .lit 1
  text : s.regs.get 18 = .lit (bp w+208)
  ptr : s.regs.get 20 = .ptr (addr (j+4))
  pos : s.regs.get 22 = .lit (addr (k+1))
  holds : Holds s.cells r w size

private def code := rv_sites% KA.snapshot [rv_pc% KA.splitNext [53],rv_pc% KA.splitNext [60]]

theorem advanceMark (h : Located s r w j size (some k)) (area : Area d w)
    (bound : k < size) (small : size < 2^64) :
    ∃ t, Family.step mask d (rv_pc% KA.splitNext [53]) s = some (rv_pc% KA.splitNext [60],t) ∧
      Found t r w j size k ∧ Still w s.cells t.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 11 (.lit (addr k))
    let b := a.set 22 (.lit (addr (k+1)))
    let c := b.set 10 (.lit 0)
    let e := c.set 11 (.lit 0)
    let t := e.set 10 (.lit 0)
    have pos : u.get 22 = .lit 0 := h.pos
    have mark : u.get 11 = .lit (addr k) := h.mark k rfl
    have add : addr k + (1:BitVec 12).signExtend 64 = addr (k+1) := by
      rw [addr,addr,BitVec.ofNat_add];rfl
    have l : b.integer (.sltu 22 9) = some (.lit 0) := by
      rw [Regs.integer,show b.get 9 = .lit 1 from h.width,show b.get 22 = .lit (addr (k+1)) from rfl,
        Value.sltu,ite_eq_right]
      rw [BitVec.ult,natEq (by omega : k+1 < 2^64)]
      change ¬decide (k+1 < 1) = true
      simp
    have upp : c.integer (.sltu 21 22) = some (.lit 0) := by
      rw [Regs.integer,show c.get 21 = .lit (addr size) from h.left,
        show c.get 22 = .lit (addr (k+1)) from rfl,Value.sltu,ite_eq_right]
      rw [BitVec.ult,natEq small,natEq (by omega : k+1 < 2^64),decide_eq_true_eq]
      omega
    obtain ⟨saved,kept⟩ := cursor h.toInside area (addr (k+1))
    refine ⟨⟨t,update w xs (addr (k+1))⟩,?_,
      ⟨h.stack,h.iter,h.width,h.text,h.ptr,rfl,saved⟩,kept⟩
    change Family.sites mask d (rv_pc% KA.splitNext [53]) ⟨u,xs⟩ code = _
    unfold code
    rw [writeReg (r:=u) 11 (.simple (.add 11 11 22)) (.lit (addr k)) (by
        intros;rw [Regs.core,Regs.simple,mark,pos,Value.add,show addr k+0 = addr k from BitVec.add_zero _]),
      writeReg (r:=a) 22 (.simple (.addi 22 11 1)) (.lit (addr (k+1))) (by
        intros;rw [Regs.core,Regs.simple,show a.get 11 = .lit (addr k) from rfl,Value.add,add]),
      alu 10 (.sltu 22 9) (.lit 0) l,alu 11 (.sltu 21 22) (.lit 0) upp,
      writeReg 10 (.or 10 10 11) (.lit 0) (by intros;rfl),
      storeStep (r:=t) .sd 8 22 32 (.lit (addr (k+1))) (area.word 24)
        (vaIter (r:=t) h.iter 32 192) rfl]
    rfl

def markRet := rv_pc% KA.splitNext [66]

structure Test (s : Model) (r : Regs) (w : Window) (j size k : Nat) : Prop
    extends Found s r w j size k where
  split : s.regs.get 26 = .lit (addr k)

structure MarkArgs (s : Model) (w : Window) (j k : Nat) : Prop where
  ra : s.regs.get 1 = .lit markRet
  key : s.regs.get 10 = .ptr (addr (j+4+k))
  ref : s.regs.get 11 = .lit (bp w+208)
  one : s.regs.get 12 = .lit 1

private def callCode := rv_sites% KA.snapshot [rv_pc% KA.splitNext [60],markRet]

theorem verifyMark (h : Found s r w j size k) :
    ∃ t, Family.step mask d (rv_pc% KA.splitNext [60]) s = some (KA.memcmp,t) ∧
      Test t r w j size k ∧ MarkArgs t w j k ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 26 (.lit (addr k))
    let b := a.set 10 (.ptr (addr (j+4+k)))
    let c := b.set 11 (.lit (bp w+208))
    let e := c.set 12 (.lit 1)
    let t := (e.set 1 (.lit ((rv_pc% KA.splitNext [64])+0x5000))).set 1 (.lit markRet)
    have length : u.get 9 = .lit 1 := h.width
    have pos : u.get 22 = .lit (addr (k+1)) := h.pos
    have ptr : a.get 20 = .ptr (addr (j+4)) := h.ptr
    have sub : addr (k+1) - 1 = addr k := by
      rw [addr,addr,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have add : addr (j+4) + addr k = addr (j+4+k) := by
      symm
      rw [addr,BitVec.ofNat_add];rfl
    refine ⟨⟨t,xs⟩,?_,⟨⟨h.stack,h.iter,h.width,h.text,h.ptr,h.pos,h.holds⟩,rfl⟩,
      ⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.splitNext [60]) ⟨u,xs⟩ callCode = _
    unfold callCode
    rw [writeReg (r:=u) 26 (.simple (.sub 26 22 9)) (.lit (addr k)) (by
        intros;rw [Regs.core,Regs.simple,pos,length,Value.sub,sub]),
      writeReg (r:=a) 10 (.simple (.add 10 20 26)) (.ptr (addr (j+4+k))) (by
        intros;rw [Regs.core,Regs.simple,ptr,show a.get 26 = .lit (addr k) from rfl,Value.add,add]),
      move (r:=b) 11 18 (.lit (bp w+208)) h.text,
      move (r:=c) 12 9 (.lit 1) h.width]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
