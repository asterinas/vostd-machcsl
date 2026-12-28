import M0.Safety.Universal
import Verification.M0.Templates.One
import Verification.M0.Templates.Two
import Verification.M0.Templates.Four
import Verification.M0.Templates.Eight

/-! Two launch contracts across the four QEMU structural templates. -/
namespace M0.Platforms
open M0.ConfigChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

def templates : List File := [dt1,dt2,dt4,dt8]

theorem layouts : VerifiedLayouts image templates := by
  refine VerifiedLayouts.cons (.of_ready One.ready ?_ ?_ ?_ ?_)
    (.cons (.of_ready Two.ready ?_ ?_ ?_ ?_)
      (.cons (.of_ready Four.ready ?_ ?_ ?_ ?_) (.cons (.of_ready Eight.ready ?_ ?_ ?_ ?_) .nil)))
  all_goals as_aux_lemma => decide +kernel

abbrev SupportedDTB := Runtime.SupportedDTB templates

private theorem editable : ∀ src ∈ templates, Family.Editable src := by decide +kernel

theorem configured {src : File} (mem : src ∈ templates) (ram : RamBank)
    (settings : List (Family.Setting src)) (enabled : Nat → Bool) :
    SupportedDTB (Family.configure src ram settings enabled) :=
  layouts.configured mem (editable src mem) ram settings enabled

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem m0_boot_safe (dt : File) (pa : PAddr) (fw hid : Nat)
    (supported : SupportedDTB dt) (fits : LaunchConditions machine image dt pa fw hid) :
    SupervisorSafety (GF := GF) image dt pa fw hid :=
  layouts.supervisor code.onBoard supported fits

theorem m0_reset_safe (dt : File) (fw : Nat) (a : Reset.Args)
    (supported : SupportedDTB dt) (fits : ResetConditions machine image dt fw a) :
    ResetSafety (GF := GF) image dt fw a :=
  layouts.reset code.onBoard supported fits

end

run_cmd do
  for (name,basis) in [(``m0_boot_safe,``Runtime.fromCertifiedDevice),
                       (``m0_reset_safe,``Runtime.fromCertifiedStub)] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms basis
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
  logInfo "Checked both launch contracts across the 1, 2, 4 and 8 CPU layouts"

end M0.Platforms
