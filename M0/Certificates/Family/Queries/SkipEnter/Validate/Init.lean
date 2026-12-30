import M0.Certificates.Family.Queries.SkipEnter.Validate.Op

/-! Construct the alignment delta and the cutoff for the sixteen-byte
loop. Both expressions are computed by the linked validator. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def code := rv_sites% KA.snapshot [Ascii.enterPC,Ascii.skipPC]
private def initPC := rv_pc% KA.fromUtf8 [23]
private def literals := rv_sites% KA.snapshot [initPC,Ascii.skipPC]
private def last (r : Regs) :=
  let t := (r.set 17 (.lit (initPC+0xb000))).set 17 (.lit FdtKeys.utf8)
  let t := ((t.set 5 (.lit 4)).set 6 (.lit 0xf0)).set 7 (.lit 0x30)
  let t := (((t.set 28 (.lit (-0x41))).set 29 (.lit (-0x40))).set 30 (.lit 0xf4)).set 31 (.lit (-0x71))
  let t := (((t.set 8 (.lit 2)).set 9 (.lit 3)).set 19 (.lit 0xe0)).set 20 (.lit 0xa0)
  (((t.set 21 (.lit 0xed)).set 22 (.lit (-0x61))).set 23 (.lit 0xc)).set 24 (.lit 0xee)

private theorem initTail (r : Regs) :
    Family.sites mask d initPC ⟨r,cs⟩ literals = some (Ascii.leadPC,Model.mk (last r) cs) := by
  kernel_rfl

theorem init (h : Live r sp dst ra j size) (width : size < 2^64) :
    ∃ t, Family.step mask d Ascii.enterPC ⟨r,cs⟩ = some (Ascii.leadPC,Model.mk t cs) ∧
      Cursor t sp dst ra j size 0 := by
  let x := addr size
  let p := addr j
  let y := x + (-15)
  let q := p + 7
  let v : PAddr := if x.ult y then 1 else 0
  let a := ((r.set 13 (.lit 0)).set 15 (.lit y)).set 14 (.ptr q)
  let b := ((a.set 16 (.lit v)).set 14 (.ptr (q &&& (-8)))).set 16 (.lit (v+(-1)))
  let c := b.set 14 (.lit (Ascii.delta p))
  let e := (c.set 15 (.lit (Ascii.threshold x))).set 16 (.lit (0-x))
  have l : a.get 12 = .lit x := h.len
  have len : (c.set 15 (.lit (Ascii.threshold x))).get 12 = .lit x := h.len
  have src : b.get 11 = .ptr p := h.ptr
  have operand : (r.set 13 (.lit 0)).get 12 = .lit x := h.len
  have ptr : ((r.set 13 (.lit 0)).set 15 (.lit y)).get 11 = .ptr p := h.ptr
  have left : (last e).get 16 = .lit (-x) := by
    change Value.lit (0-x) = _
    rw [show (0:PAddr)-x = -x from BitVec.zero_sub x]
  refine ⟨last e,?_,⟨h.ra,h.stack,h.out,h.ptr,h.len⟩,rfl,rfl,?_,left⟩
  · change Family.sites mask d Ascii.enterPC ⟨r,cs⟩ code = _
    unfold code
    rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0,
      writeReg 15 (.simple (.addi 15 12 0xff1)) (.lit y) (by
        intros;rw [Regs.core,Regs.simple,operand];rfl),
      writeReg 14 (.simple (.addi 14 11 7)) (.ptr q) (by
        intros;rw [Regs.core,Regs.simple,ptr];rfl),
      cmp (r := a) 16 12 15 l (show a.get 15 = .lit y by rfl)]
    rw [writeReg 14 (.andi 14 14 0xff8) (.ptr (q &&& (-8))) (by
        intros;rw [Regs.core];rfl),
      M0.Runtime.Reloc.Family.Queries.Nop.addStep 16 0xfff (.lit (v+(-1))) (by rfl),
      writeReg (r := b) 14 (.simple (.sub 14 14 11)) (.lit (Ascii.delta p)) (by
        intros;rw [Regs.core,Regs.simple,src];rfl),
      writeReg (r := c) 15 (.simple (.and 15 16 15)) (.lit (Ascii.threshold x)) (by intros;rfl),
      writeReg (r := c.set 15 (.lit (Ascii.threshold x))) 16 (.simple (.sub 16 0 12)) (.lit (0-x)) (by
        intros;rw [Regs.core,Regs.simple,len];rfl)]
    exact initTail e
  change Value.lit (Ascii.threshold (Ascii.idx size)) = _
  rw [Ascii.threshold_eq width]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
