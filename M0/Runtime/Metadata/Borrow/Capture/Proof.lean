import M0.Runtime.Metadata.Borrow.Capture.Spec
import M0.Runtime.Metadata.Borrow.Segment.Steps

namespace M0.Runtime.Metadata.Borrow.Capture
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open M0.Early.Instruction (execute)

def ops : List Instruction :=
  let pc := Publish.exitPC
  [⟨pc,pc+2,.load .ld 10 8 0⟩,
   ⟨pc+2,pc+4,.load .ld 10 10 0⟩,
   ⟨pc+4,pc+6,.store .sd 2 10 48⟩,
   ⟨pc+6,pc+8,.core (.simple (.branch .BNE 10 0 0x1f52))⟩]

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {s : State} {p n : PAddr}

private theorem executeAll (h : Ready s p n) :
    execute imageBank Publish.exitPC s ops =
      some ((if n != 0 then setupPC else emptyPC),
        ⟨s.regs.set 10 n,put (physical (s.regs.get 2 + 48)) 8 n s.mem⟩) := by
  unfold ops
  erw [Segment.deref h.head,Segment.deref h.count,RegMap.set_set_same,
    Segment.store (op := .sd) h.legal h.slot n,
    PadIntegral.branch (dest := setupPC) (n != 0) (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem run (h : Ready s p n) :
    ∃ t, Early.run Publish.exitPC s sites imageBank =
      some ((if n != 0 then setupPC else emptyPC),t) ∧ Post s t n :=
  ⟨_,Instruction.link decoded (executeAll h),rfl,rfl,⟨h.legal,same h.slot _⟩,Writes.store ..⟩

theorem enter (h : Ready s p n) (positive : n ≠ 0) :
    ∃ t, Early.run Publish.exitPC s sites imageBank = some (setupPC,t) ∧ Post s t n := by
  simpa only [ite_eq_left (bne_iff_ne.mpr positive)] using run h

end M0.Runtime.Metadata.Borrow.Capture
