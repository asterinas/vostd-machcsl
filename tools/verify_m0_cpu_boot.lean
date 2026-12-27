import verify_m0_args
import verify_m0_cpus
import M0.Runtime.Reloc.Family.Settings
import M0.Runtime.Reloc.Family.Choices.Launch

/-! Apply the two-slot ELF certificate to all nonempty enabled subsets.
Build both imports as described in docs/m0.md before running this file. -/

namespace M0.CpuChecks
open MachCSL
attribute [local instance] cpuBoard cpuWindow

open M0.Runtime M0.Runtime.Reloc.Family

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private def left := (Slot.find src 0).get (by decide +kernel)
private def right := (Slot.find src 1).get (by decide +kernel)
private def clock := (timebaseField src).get (by decide +kernel)
private def fields : List (Setting src) :=
  [(left.regField,3),(right.regField,13),(clock,12000000)]

example : Setting.Disjoint fields := by decide +kernel
example : Setting.applyAll board.ram fields = both := by kernel_rfl

/-- The two slots describe a subset of the board, with independent choices
of status and sparse physical IDs. The count is computed from these choices. -/
def choices : Selections ArgumentChecks.family both :=
  (shared.selections? ArgumentChecks.family (base := both)
    (Agreement.check (by kernel_rfl))).get (by kernel_rfl)

def layout := choices.layout

theorem anySelection (on : Nat → Bool) :
    Runtime.discover (layout.file on) = some ⟨board.ram,layout.ids on⟩ ∧
    (layout.ids on).length = layout.harts on := by
  rw [← show layout.resources.ram = board.ram from by kernel_rfl]
  exact layout.decoded on

private def secondOnly (off : Nat) :=
  (layout.isa.plan.rounds.drop 1).any (fun r => r.pos == off)

private def firstOnly (off : Nat) := !secondOnly off

example : deviceFits machine image (layout.file (fun _ => false)) pa 0x200000 3 0 = false :=
  by kernel_rfl
example : layout.file firstOnly = only3 := by kernel_rfl
example : layout.file secondOnly = only13 := by kernel_rfl
example : layout.harts secondOnly = 1 := by kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem selectedBoot (on : Nat → Bool) (hid : Nat)
    (fits : deviceFits machine image (layout.file on) pa 0x200000 hid (layout.harts on) = true) :
    Reached (GF := GF) (layout.file on) hid :=
  choices.supervisor on ArgumentChecks.code.onBoard fits

theorem movedBoot : Reached (GF := GF) both 13 := by
  rw [← show layout.file (fun _ => true) = both from by kernel_rfl]
  exact selectedBoot (fun _ => true) 13 (by kernel_rfl)

theorem live13 : Reached (GF := GF) only13 13 := by
  rw [← show layout.file secondOnly = only13 from by kernel_rfl]
  exact selectedBoot secondOnly 13 (by kernel_rfl)

theorem live3 : Reached (GF := GF) only3 3 := by
  rw [← show layout.file firstOnly = only3 from by kernel_rfl]
  exact selectedBoot firstOnly 3 (by kernel_rfl)

run_cmd do
  let old ← Lean.collectAxioms ``M0.Runtime.fromCertifiedDevice
  for proof in [``anySelection,``selectedBoot,``movedBoot,``live13,``live3] do
    let deps ← Lean.collectAxioms proof
    let new := deps.filter fun ax => ax == ``sorryAx || !old.contains ax
    Lean.logInfo m!"{proof} additional dependencies {new}"
    unless new.isEmpty do throwError "unexpected dependencies"

end M0.CpuChecks
