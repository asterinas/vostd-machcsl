import M0.Certificates.Family.Queries.SkipEnter.Validate.Wide
import M0.Certificates.Family.Queries.SkipEnter.Validate.Switch

/-! The aligned loop advances by sixteen. The last block may end
exactly at the end of the slice. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

theorem wide {r : Regs} {cs : Cells} {i : Nat} (text : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i+16 ≤ size)
    (aligned : (Ascii.atByte (addr j) i).toNat % 8 = 0) :
    ∃ n t, Family.run mask d Ascii.widePC ⟨r,cs⟩ n = some (Ascii.resultPC,Model.mk t cs) ∧
      Live t sp dst ra j size := by
  have bound := text.inside
  have small := text.small
  obtain ⟨u,one,cur⟩ := wideStep (cs := cs) text h hi aligned
  obtain ⟨z,two,more⟩ := bump (d := d) (mask := mask) (cs := cs) cur hi (by omega)
  by_cases lt : i+16 < size-15
  · obtain ⟨n,t,tail,out⟩ := wide (cs := cs) text more (by omega) (Ascii.again aligned)
    refine ⟨n+1+1,t,?_,out⟩
    rw [Family.run,one,Option.bind_some,Family.run,two,ite_eq_left lt,Option.bind_some]
    exact tail
  obtain ⟨n,t,tail,out⟩ := switch (cs := cs) text more hi
  refine ⟨n+1+1,t,?_,out⟩
  rw [Family.run,one,Option.bind_some,Family.run,two,ite_eq_right lt,Option.bind_some]
  exact tail
termination_by size - i
decreasing_by omega

private def code := rv_sites% KA.snapshot [Ascii.choosePC,Ascii.widePC]

theorem choose (text : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i < size)
    (aligned : Ascii.low (addr j) i = 0) :
    ∃ n t, Family.run mask d Ascii.choosePC ⟨r,cs⟩ n = some (Ascii.resultPC,Model.mk t cs) ∧
      Live t sp dst ra j size := by
  have bound := text.inside
  have small := text.small
  have test : bcond .BGEU (addr i) (addr (size-15)) = !decide (i < size-15) :=
    congrArg (!·) (Ascii.ult (by omega) (by omega))
  have one : Family.step mask d Ascii.choosePC ⟨r,cs⟩ =
      some ((if i < size-15 then Ascii.widePC else Ascii.switchPC),Model.mk r cs) := by
    change Family.sites mask d Ascii.choosePC ⟨r,cs⟩ code = _
    unfold code
    rw [branch .BGEU 13 15 0x2a (addr i) (addr (size-15)) Ascii.switchPC Ascii.widePC
      h.pos h.stop,test]
    by_cases lt : i < size-15 <;> simp [lt]
  by_cases lt : i < size-15
  · obtain ⟨n,t,tail,out⟩ := wide (cs := cs) text h (by omega) (Ascii.aligned aligned)
    refine ⟨n+1,t,?_,out⟩
    rw [Family.run,one,ite_eq_left lt,Option.bind_some]
    exact tail
  obtain ⟨n,t,tail,out⟩ := switch (cs := cs) text h (by omega)
  refine ⟨n+1,t,?_,out⟩
  rw [Family.run,one,ite_eq_right lt,Option.bind_some]
  exact tail

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
