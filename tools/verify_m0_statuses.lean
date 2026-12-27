import verify_m0_args
import verify_m0_isa
import M0.Runtime.Reloc.Family.Choices

/-! Join the two checks for one layout. No particular board, number of
slots, active set, RAM placement or boot hart occurs in these theorems.
Compile the two imported tools for the same ELF and DTB first. -/

namespace M0.StatusChecks
open MachCSL M0.Runtime M0.Runtime.Reloc M0.Runtime.Reloc.Family

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def layout : CpuLayout image src src where
  isa := ⟨plan,check⟩
  tree := (Fdt.parse src).get (by decide +kernel)
  resources := (Runtime.discover src).get (by decide +kernel)
  source := by unfold Edit.packed; decide +kernel
  packed := by unfold Edit.packed; decide +kernel
  agreement := Agreement.refl _ _
  parser := by kernel_rfl
  parsed := by kernel_rfl
  slots := slots
  census := by kernel_rfl
  prior := by kernel_rfl

theorem discovered (on : Nat → Bool) :
    Runtime.discover (layout.file on) = some ⟨layout.resources.ram,layout.ids on⟩ ∧
      (layout.ids on).length = layout.harts on :=
  layout.decoded on

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args} (on : Nat → Bool)
    (cpu : layout.cpuCheck on ArgumentChecks.family = true)
include cpu

theorem supervisor
    (fits : deviceFits machine image (layout.file on) pa fw hid (layout.harts on) = true) :
    ∃ (s : Selection machine (layout.file on) pa fw hid) (ap : Nat),
      let n := ap + Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  fromChoicesDevice layout on ArgumentChecks.family cpu ArgumentChecks.code.onBoard fits

theorem reset
    (fits : stubFits machine image (layout.file on) fw a (layout.harts on) = true) :
    ∃ (s : Selection machine (layout.file on) a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap + Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index a image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  fromChoicesStub layout on ArgumentChecks.family cpu ArgumentChecks.code.onBoard fits

run_cmd do
  for (result,basis) in [(``supervisor,``Runtime.fromCertifiedDevice),
                          (``reset,``Runtime.fromCertifiedStub)] do
    let old ← Lean.collectAxioms basis
    let extra := (← Lean.collectAxioms result).filter fun ax => !old.contains ax
    unless extra.isEmpty do throwError "{result} added dependencies {extra}"
    Lean.logInfo m!"{result} checked for {plan.rounds.length} CPU slots"

end M0.StatusChecks
