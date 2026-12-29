import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Borrow.Segment.Stores

/-! Straight-line steps for the segment iterator and constructor.
Operand registers and immediates come from the decoded instruction. -/
namespace M0.Runtime.Metadata.Steps
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open M0.Early.Instruction (execute)

variable {pc npc : PAddr} {r : RegMap} {m : Memory} {xs : List Instruction}
    {rs rt d : Reg} {k : BitVec 12} {bank : RamBank}

theorem addi (v : PAddr) (eq : r.get rs + k.signExtend 64 = v := by rfl)
    (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.addi d rs k))⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,ite_eq_left nz,applyWord_eq,eq]

theorem sub (v : PAddr) (eq : r.get rs - r.get rt = v := by rfl)
    (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.sub d rs rt))⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  apply PadIntegral.core
  simp only [Action.compute,computeSimple,ite_eq_left nz,applyWord_eq,eq]

theorem alu {op : IntegerOp} (v : PAddr) (eq : op.value r = v := by rfl)
    (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.alu d op⟩::xs) =
      execute bank npc ⟨r.set d v,m⟩ xs := by
  have ne : d ≠ 0#5 := nz
  simp only [execute,ite_true,Act.run,ite_eq_right ne,eq,Option.bind_some]
  rfl

theorem jump {off : BitVec 21} (dest : PAddr)
    (eq : pc + off.signExtend 64 = dest := by kernel_rfl)
    (even : dest.toNat % 2 = 0 := by decide +kernel) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.jump 0 off⟩::xs) =
      execute bank dest ⟨r,m⟩ xs := by
  simp only [execute,ite_true,Act.run,eq,even,Option.bind_some]
  rfl

end M0.Runtime.Metadata.Steps
