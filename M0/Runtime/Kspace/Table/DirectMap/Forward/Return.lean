import M0.Runtime.Kspace.Table.DirectMap.Forward.Code
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Allocation.Frame

/-! Cursor::move_forward writes the next position and restores the
calling context. The address of the cursor is independent of the
stack. Only its position word must be disjoint from the saved link. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 1300000

structure Post (s t : State) (base dest sp ra : PAddr) : Prop where
  stack : t.regs.get 2 = sp
  ra : t.regs.get 1 = ra
  keeps : ∀ k : BitVec 5, k ∉ [1,2] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem (physical (base + 80)) 8
  read : Read imageBank t.mem (base + 80) 8 dest

theorem run (s : State) (base dest sp ra : PAddr)
    (cursor : s.regs.get 10 = base) (target : s.regs.get 11 = dest)
    (stack : s.regs.get 2 = sp + (-16)) (link : Read imageBank s.mem (sp + (-8)) 8 ra)
    (slot : legal (base + 80) 8 imageBank = true) (free : Has s.mem (physical (base + 80)) 8)
    (apart : M0.apart (physical (base + 80)) 8 (physical (sp + (-8))) 8) :
    ∃ t, Early.run writePC s Forward.write imageBank = some (jumpPc ra,t) ∧
      Post s t base dest sp ra := by
  have edit := Writes.store s.mem (physical (base + 80)) 8 dest
  have saved : Read imageBank (put (physical (base + 80)) 8 dest s.mem) (sp + (-8)) 8 ra :=
    ⟨link.1,edit.keep link.2 apart⟩
  have atLink : s.regs.get 2 + 8 = sp + (-8) := by rw [stack,BitVec.add_assoc]; rfl
  have high : s.regs.get 2 + 16 = sp := by
    rw [stack,BitVec.add_assoc,show (-16 : PAddr) + 16 = 0#64 by decide,BitVec.add_zero]
  refine ⟨⟨(s.regs.set 1 ra).set 2 sp,put (physical (base + 80)) 8 dest s.mem⟩,?_,
    rfl,rfl,?_,edit,⟨slot,same free dest⟩⟩
  · apply Instruction.link (ops := rv_ops% Forward.write) (by kernel_rfl)
    erw [Segment.store (op := .sd) slot free dest (by exact congrArg (· + 80) cursor)
      (by exact target),PadIntegral.load (op := .ld) saved (by exact atLink),
      PadIntegral.adjust sp (by exact high),PadIntegral.jump (dest := jumpPc ra) (by rfl)]
    rfl
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2]

end M0.Runtime.Kspace.Table.DirectMap.Forward.Return
