import M0.Certificates.Family.Queries.SkipEnter.Validate.Words
import M0.Certificates.Family.Queries.SkipEnter.Validate.Op

/-! Load and test one sixteen-byte chunk, including both protected-range
checks and the linked AUIPC/LD pair for the high-bit mask. -/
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

private def body := rv_sites% KA.snapshot [Ascii.widePC,Ascii.bumpPC]
private def nextCode := rv_sites% KA.snapshot [Ascii.bumpPC,Ascii.switchPC]

theorem wideStep (text : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i+16 ≤ size)
    (aligned : (Ascii.atByte (addr j) i).toNat % 8 = 0) :
    ∃ t, Family.step mask d Ascii.widePC ⟨r,cs⟩ = some (Ascii.bumpPC,Model.mk t cs) ∧
      Cursor t sp dst ra j size i := by
  let p := addr j + addr i
  let x := Early.read d.text (j + i) 8
  let y := Early.read d.text (j + i + 8) 8
  let top := (rv_pc% KA.fromUtf8 [53]) + 0x2000
  let a := ((r.set 18 (.ptr p)).set 25 (.lit x)).set 18 (.lit y)
  let b := (a.set 26 (.lit top)).set 26 (.lit Ascii.mask)
  let t := (b.set 18 (.lit (y ||| x))).set 18 (.lit 0)
  have one : Nop.byte mask d cs .ld (p+0) (.lit x) := by
    rw [show p+(0:PAddr) = p from BitVec.add_zero p]
    exact word text (by omega) aligned
  have two : Nop.byte mask d cs .ld (p+8) (.lit y) := by
    have ea : p+8 = addr j + addr (i+8) := by
      unfold p
      rw [BitVec.add_assoc]; simp only [addr,BitVec.ofNat_add];rfl
    have al : (addr j + addr (i+8)).toNat % 8 = 0 := by
      rw [← ea,BitVec.toNat_add]
      change (p.toNat + 8) % 2^64 % 8 = 0
      change p.toNat % 8 = 0 at aligned
      omega
    rw [ea]
    unfold y
    rw [Nat.add_assoc]
    exact word text (by omega) al
  have location : top + ((0x86e#12).signExtend 64) = FdtKeys.mask := by unfold top;decide +kernel
  have ro : fetch d cs .ld (.lit (top + ((0x86e#12).signExtend 64))) = some (.lit Ascii.mask) :=
    by rw [location];exact maskRead text (by omega)
  have clear : (y ||| x) &&& Ascii.mask = 0 := clean text hi
  refine ⟨t,?_,⟨h.ra,h.stack,h.out,h.ptr,h.len⟩,h.pos,h.start,h.stop,h.last⟩
  change Family.sites mask d Ascii.widePC ⟨r,cs⟩ body = _
  unfold body
  rw [writeReg 18 (.simple (.add 18 11 13)) (.ptr p) (by
      intros;rw [Regs.core,Regs.simple,h.ptr,h.pos];rfl),
    byte .ld 25 0 (.lit x) one (by rfl),byte .ld 18 8 (.lit y) two (by rfl),
    M0.Runtime.Reloc.Family.Queries.SkipTail.update 26 ((rv_pc% KA.fromUtf8 [53])+0x2000),
    load (a := top) 26 26 0x86e (.lit Ascii.mask) (by rfl) ro,
    writeReg (r := b) 18 (.or 18 18 25) (.lit (y ||| x)) (by intros;rfl),
    writeReg 18 (.simple (.and 18 18 26)) (.lit 0) (by
      intro u v
      let q := b.set 18 (.lit (y ||| x))
      have right : q.get 26 = .lit Ascii.mask := rfl
      have left : q.get 18 = .lit (y ||| x) := rfl
      change Regs.core u v q _ = _
      rw [Regs.core,Regs.simple,right,left,Value.band,clear])]
  rfl

theorem bump (h : Cursor r sp dst ra j size i) (hi : i+16 ≤ size) (width : size < 2^64) :
    ∃ u, Family.step mask d Ascii.bumpPC ⟨r,cs⟩ =
      some ((if i+16 < size-15 then Ascii.widePC else Ascii.switchPC),Model.mk u cs) ∧
      Cursor u sp dst ra j size (i+16) := by
  let a := r.set 13 (.lit (addr (i+16)))
  have add : (r.get 13).add (.lit ((16#12).signExtend 64)) = some (.lit (addr (i+16))) := by
    rw [h.pos,Value.add]
    simp only [addr,BitVec.ofNat_add];rfl
  have test : bcond .BLTU (addr (i+16)) (addr (size-15)) = decide (i+16 < size-15) :=
    Ascii.ult (by omega) (by omega)
  refine ⟨a,?_,⟨h.ra,h.stack,h.out,h.ptr,h.len⟩,rfl,h.start,h.stop,h.last⟩
  change Family.sites mask d Ascii.bumpPC ⟨r,cs⟩ nextCode = _
  unfold nextCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 13 16 (.lit (addr (i+16))) add,
    branch (r := a) .BLTU 13 15 (-0x22) (addr (i+16)) (addr (size-15))
      Ascii.widePC Ascii.switchPC rfl h.stop,test]
  simp only [decide_eq_true_eq]

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
