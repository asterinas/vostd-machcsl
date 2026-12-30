import M0.Runtime.PadIntegral.Steps

/-! Register OR for any destination and source pair. -/
namespace M0.Runtime.PadIntegral
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

theorem combine {pc npc : PAddr} {d rs rt : Reg} {bank : RamBank}
    {xs : List Instruction} (v : PAddr) (eq : r.get rs ||| r.get rt = v := by rfl)
    (nz : d ≠ 0 := by decide) :
    Instruction.execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.or d rs rt)⟩::xs) =
      Instruction.execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,checkedWrite,ite_eq_left nz,applyWord_eq,eq]

end M0.Runtime.PadIntegral
