import Verification.M0.Trace.Source

/-! Add RAM substitution to the checked source trace. Import Trace.Source
alone when no certificate transfer is required. -/
namespace M0.ArgumentChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def template : Family.Template image dt harts :=
  ⟨family,⟨by kernel_rfl,by kernel_rfl,by decide +kernel,by decide +kernel⟩⟩

/-- Apply the template to any DTB differing only in the memory bank. -/
def forLayout {target : File} (layout : Family.Layout dt target) :
    Reloc.Certificate image target harts :=
  template.instantiate layout

section
variable [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {target : File} {fw : Nat}

/-- The template and linked image are checked once, independently of the target bank. -/
theorem familyThroughFormat {a : Reset.Args} (layout : Family.Layout dt target)
    (fits : Runtime.stubFits machine image target fw a harts = true) :
    ResetSafety (GF := GF) image target fw a :=
  fromFamilyStub template layout code.onBoard fits

theorem familySupervisor {pa : PAddr} {hid : Nat} (layout : Family.Layout dt target)
    (fits : Runtime.deviceFits machine image target pa fw hid harts = true) :
    SupervisorSafety (GF := GF) image target pa fw hid :=
  fromFamilyDevice template layout code.onBoard fits

end

run_cmd do
  let deps :=
    (← Lean.collectAxioms ``familyThroughFormat) ++ (← Lean.collectAxioms ``familySupervisor)
  let unexpected := deps.filter fun n => n == ``sorryAx || n.toString.startsWith "M0."
  unless unexpected.isEmpty do
    throwError "unexpected client axioms {unexpected}"

end M0.ArgumentChecks
