import M0.Runtime.Kspace.Table.DirectMap.Branch.Spec

/-! Pass the cursor and mapping item on the vacant path. For
a present PTE, form both PC-relative diagnostic arguments. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1700000

variable {s t : State} {limit sp cursor item : PAddr}
open PadIntegral (core literal move)

def sent (s : State) (sp cursor item : PAddr) :=
  let t := ((s.set 10 (sp + 24)).set 11 cursor).set 12 item
  (t.set 1 (PcRel.upper replaceCall KA.replaceEntry)).set 1 replaceReturn

def reported (s : State) :=
  let t := (s.set 10 (PcRel.upper Check.presentPC diagnostic)).set 11 (PcRel.upper infoPC location)
  let t := ((t.set 10 diagnostic).set 12 location).set 11 0x47
  (t.set 1 (PcRel.upper panicCall KA.mapPanic)).set 1 panicReturn

theorem replaceRun (h : Ready s sp cursor item) :
    Early.run Check.vacantPC s replace imageBank = some (KA.replaceEntry,sent s sp cursor item) := by
  apply Instruction.link (ops := rv_ops% replace) (by kernel_rfl)
  erw [Steps.addi (sp + 24) (by exact congrArg (· + 24) h.stack),move cursor (by exact h.table),
    move item (by exact h.value),core 1 (PcRel.upper replaceCall KA.replaceEntry)]
  kernel_rfl

theorem reportRun (s : State) :
    Early.run Check.presentPC s report imageBank = some (KA.mapPanic,reported s) := by
  apply Instruction.link (ops := rv_ops% report) (by kernel_rfl)
  erw [core 10 (PcRel.upper Check.presentPC diagnostic),core 11 (PcRel.upper infoPC location),
    core 10 diagnostic,core 12 location,literal 0x47,core 1 (PcRel.upper panicCall KA.mapPanic)]
  kernel_rfl

end M0.Runtime.Kspace.Table.DirectMap.Branch
