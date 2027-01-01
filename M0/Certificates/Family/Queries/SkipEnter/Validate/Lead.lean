import M0.Certificates.Family.Queries.SkipEnter.Validate.Op

/-! Advance one unaligned byte, or dispatch to the aligned loop when
the current byte is the first byte of an aligned word. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def readCode := rv_sites% KA.snapshot [Ascii.leadPC,Ascii.checkPC]
private def alignCode := rv_sites% KA.snapshot [Ascii.checkPC,Ascii.choosePC]
private def incCode := rv_sites% KA.snapshot [Ascii.skipPC,Ascii.leadPC]

private theorem read (t : Text mask d j size) (hi : i < size) :
    Nop.byte mask d cs .lb ((addr j + addr i)+0) (.lit ((d.text (j + i)).signExtend 64)) := by
  have inside := t.inside
  have check := ByteScan.Storage.read (d := d) (h := mask) .tree .signed
    (Model.mk (fun _ => .lit 0) cs) (j + i) (decide_eq_true (t.free i hi))
    (by change _ < d.size; omega) t.small
  dsimp only at check
  have idx : addr j + addr i = BitVec.ofNat 64 (j + i) := by rw [BitVec.ofNat_add]; rfl
  rw [idx]
  exact ⟨of_decide_eq_true check.1,check.2⟩

theorem leading (t : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i < size) :
    ∃ u, Family.step mask d Ascii.leadPC ⟨r,cs⟩ = some (Ascii.checkPC,Model.mk u cs) ∧
      Cursor u sp dst ra j size i := by
  let p := addr j + addr i
  let v := (d.text (j + i)).signExtend 64
  let a := r.set 18 (.ptr p)
  let b := a.set 18 (.lit v)
  have test : bcond .BLT v 0 = false := Ascii.nonnegative (t.ascii i hi)
  refine ⟨b,?_,⟨h.ra,h.stack,h.out,h.ptr,h.len⟩,h.pos,h.start,h.stop,h.last⟩
  change Family.sites mask d Ascii.leadPC ⟨r,cs⟩ readCode = _
  unfold readCode
  rw [writeReg 18 (.simple (.add 18 11 13)) (.ptr p)
      (by intros;rw [Regs.core,Regs.simple,h.ptr,h.pos];rfl),
    byte .lb 18 18 0 (.lit v) (read t hi) (by rfl),
    branch (r := b) .BLT 18 0 0x56 v 0 (rv_pc% KA.fromUtf8 [69]) Ascii.checkPC rfl rfl,test]
  rfl

theorem alignment (h : Cursor r sp dst ra j size i) :
    ∃ u, Family.step mask d Ascii.checkPC ⟨r,cs⟩ =
      some ((if Ascii.low (addr j) i = 0 then Ascii.choosePC else Ascii.skipPC),Model.mk u cs) ∧
      Cursor u sp dst ra j size i := by
  let v := Ascii.delta (addr j) - addr i
  let low := Ascii.low (addr j) i
  let b := (r.set 18 (.lit v)).set 18 (.lit low)
  refine ⟨b,?_,⟨h.ra,h.stack,h.out,h.ptr,h.len⟩,h.pos,h.start,h.stop,h.last⟩
  change Family.sites mask d Ascii.checkPC ⟨r,cs⟩ alignCode = _
  unfold alignCode
  rw [writeReg 18 (.simple (.sub 18 14 13)) (.lit v)
      (by intros;rw [Regs.core,Regs.simple,h.start,h.pos];rfl),
    writeReg 18 (.andi 18 18 7) (.lit low) (by intros;rfl),
    branch (r := b) .BNE 18 0 (-26) low 0 Ascii.skipPC Ascii.choosePC rfl rfl]
  by_cases eq : Ascii.low (addr j) i = 0
  · rw [ite_eq_left eq,show bcond .BNE low 0 = false by change (Ascii.low (addr j) i != (0:PAddr)) = false;rw [eq];rfl]
    rfl
  rw [ite_eq_right eq,show bcond .BNE low 0 = true from bne_iff_ne.mpr eq]
  rfl

theorem tick (h : Cursor r sp dst ra j size i) (hi : i < size) (width : size < 2^64) :
    ∃ u, Family.step mask d Ascii.skipPC ⟨r,cs⟩ =
      some ((if i+1 < size then Ascii.leadPC else Ascii.resultPC),Model.mk u cs) ∧
      Cursor u sp dst ra j size (i+1) := by
  let a := r.set 13 (.lit (addr (i+1)))
  have add : (r.get 13).add (.lit ((1#12).signExtend 64)) = some (.lit (addr (i+1))) := by
    rw [h.pos]
    change some (Value.lit (Ascii.idx i + 1)) = _
    rw [Ascii.idx_succ]
    rfl
  have test : bcond .BGEU (addr (i+1)) (addr size) = !decide (i+1 < size) :=
    congrArg (!·) (Ascii.ult (by omega) width)
  refine ⟨a,?_,⟨h.ra,h.stack,h.out,h.ptr,h.len⟩,rfl,h.start,h.stop,h.last⟩
  change Family.sites mask d Ascii.skipPC ⟨r,cs⟩ incCode = _
  unfold incCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 13 1 (.lit (addr (i+1))) add,
    branch (r := a) .BGEU 13 12 0x162 (addr (i+1)) (addr size) Ascii.resultPC Ascii.leadPC rfl h.len,test]
  by_cases eq : i+1 < size <;> simp [eq]

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
