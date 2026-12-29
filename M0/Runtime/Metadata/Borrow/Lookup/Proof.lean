import M0.Runtime.Metadata.Borrow.Lookup.Spec
import M0.Runtime.Metadata.Borrow.Segment.Steps

namespace M0.Runtime.Metadata.Borrow.Lookup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open M0.Early.Instruction (execute)
open Index (loadPC)

set_option maxHeartbeats 750000
set_option maxRecDepth 32768

def ops : List Instruction :=
  let p := loadPC
  [⟨p,p+4,.load .ld 10 26 0⟩,
   ⟨p+4,p+6,.load .ld 11 2 72⟩,
   ⟨p+6,p+10,.load .ld 24 11 0⟩,
   ⟨p+10,p+14,.core (.andi 11 10 1)⟩,
   ⟨p+14,p+18,.core (.simple (.branch .BNE 11 0 0x1f8))⟩]

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {s : State} {ptr base pa : PAddr}

private theorem executeAll (h : Ready s ptr base pa) (pte : PAddr) :
    execute imageBank loadPC (Skip.withEntry pa pte s) ops =
      some (dest pte,Skip.withEntry pa pte ⟨result s.regs base pte,s.mem⟩) := by
  have read := Segment.Cell.here s pte h.access h.addr
  have stack := Segment.Cell.far (pte := pte) h.slot h.frame
  have page := Segment.Cell.far (pte := pte) h.basePtr h.field
  unfold ops
  erw [Segment.deref read,PadIntegral.load (op := .ld) (x := ptr) stack,
    Segment.deref page,PadIntegral.core 11 (pte &&& 1) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    PadIntegral.branch (dest := hitPC) (pte &&& 1 != 0) (by decide +kernel)
      (by rfl) (by kernel_rfl)]
  simp only [execute,RegMap.set_comm _ 11 24 _ _ (by decide),RegMap.set_set_same]
  rfl

theorem run (h : Ready s ptr base pa) (pte : PAddr := 0) :
    ∃ t, Early.run loadPC (Skip.withEntry pa pte s) sites imageBank =
      some (dest pte,Skip.withEntry pa pte t) ∧ Post s t base pte :=
  ⟨_,Instruction.link decoded (executeAll h pte),rfl,rfl,rfl,rfl,rfl⟩

end M0.Runtime.Metadata.Borrow.Lookup
