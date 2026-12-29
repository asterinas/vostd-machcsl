import M0.Runtime.PadIntegral.Steps

/-! Normalize the RV64 arithmetic used to index successive page tables.
The input and output registers are taken from the decoded instruction. -/
namespace M0.Runtime.Metadata.Borrow.Segment
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open M0.Early.Instruction (execute)

variable {pc npc : PAddr} {m : Memory} {r : RegMap} {xs : List Instruction}
    {rs rt d : Reg} {k : BitVec 6} {bank : RamBank}

theorem add (v : PAddr) (eq : r.get rs + r.get rt = v := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.add d rs rt))⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,ite_eq_left nz,applyWord_eq,eq]

theorem mask (v : PAddr) (eq : r.get rs &&& r.get rt = v := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.and d rs rt))⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,ite_eq_left nz,applyWord_eq,eq]

theorem shl (v : PAddr) (eq : r.get rs <<< k.toNat = v := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.slli d rs k))⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,ite_eq_left nz,withWord_eq,eq]

theorem shr (v : PAddr) (eq : r.get rs >>> k.toNat = v := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.srli d rs k))⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,ite_eq_left nz,withWord_eq,eq]

end M0.Runtime.Metadata.Borrow.Segment
