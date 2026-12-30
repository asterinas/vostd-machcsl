import M0.Certificates.Family.Queries.SkipEnter.Validate.Tail

/-! Switch from word loads to the final partial chunk. An exact fit
jumps straight to the successful return without reading the next byte. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

private def code := rv_sites% KA.snapshot [Ascii.switchPC,Ascii.setupPC]
private def guard := rv_sites% KA.snapshot [Ascii.finishPC,rv_pc% KA.fromUtf8 [105]]

private theorem exactEnd (h : Cursor r sp dst ra j size size) :
    Family.run mask d Ascii.finishPC ⟨r,cs⟩ 2 = some (Ascii.resultPC,Model.mk r cs) := by
  have test : bcond .BLTU (addr size) (addr size) = false := by
    rw [bcond,BitVec.ult_eq_decide];simp
  have one : Family.step mask d Ascii.finishPC ⟨r,cs⟩ =
      some (rv_pc% KA.fromUtf8 [105],Model.mk r cs) := by
    change Family.sites mask d Ascii.finishPC ⟨r,cs⟩ guard = _
    unfold guard
    rw [branch .BLTU 13 12 (-0xd8) (addr size) (addr size) Ascii.leadPC
      (rv_pc% KA.fromUtf8 [105]) h.pos h.len,test]
    rfl
  rw [Family.run,one,Option.bind_some];rfl

theorem switch (text : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i ≤ size) :
    ∃ n t, Family.run mask d Ascii.switchPC ⟨r,cs⟩ n = some (Ascii.resultPC,Model.mk t cs) ∧
      Live t sp dst ra j size := by
  have within := text.inside
  have small := text.small
  have check : bcond .BGEU (addr i) (addr size) = !decide (i < size) :=
    congrArg (!·) (Ascii.ult (by omega) (by omega))
  have step : Family.step mask d Ascii.switchPC ⟨r,cs⟩ =
      some ((if i < size then Ascii.setupPC else Ascii.finishPC),Model.mk r cs) := by
    change Family.sites mask d Ascii.switchPC ⟨r,cs⟩ code = _
    unfold code
    rw [branch .BGEU 13 12 0x96 (addr i) (addr size) Ascii.finishPC Ascii.setupPC
      h.pos h.len,check]
    by_cases lt : i < size <;> simp [lt]
  by_cases lt : i < size
  · obtain ⟨n,t,body,live⟩ := tail (cs := cs) text h lt
    refine ⟨n+1,t,?_,live⟩
    rw [Family.run,step,ite_eq_left lt,Option.bind_some]
    exact body
  have eq : i = size := by omega
  subst i
  refine ⟨3,r,?_,h.toLive⟩
  rw [Family.run,step,ite_eq_right lt,Option.bind_some]
  exact exactEnd h

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
