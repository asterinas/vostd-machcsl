import Verification.M0.Direct
import Verification.M0.Plan
import Verification.M0.Regression.Width.Arguments
import Verification.M0.Regression.Width.Reservations
import Verification.M0.Regression.Width.Initrd
import Verification.M0.Regression.Width.Probe

/-! Changing the width of a CPU property moves the following nodes.
The shared search and CPU patterns miss. Full replay still yields a
certificate that can be instantiated on independently supplied DTBs. -/
namespace M0.WidthProbe
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family FromFile M0.FileChecks
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def certificate := fromSearches target loopPlan traversal arguments_ok reservations_ok initramfs_ok
  (by decide +kernel) loopOK stable

theorem file : BootFile target := BootFile.of_searches certificate

theorem compatible : Cached certificate ⟨loopPlan,loopOK⟩ :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩

theorem profile : Uniform image target :=
  .loop (c := certificate) (p := ⟨loopPlan,loopOK⟩) compatible stable

def template : Family.Template image target (harts target) :=
  ⟨certificate,by change FromFile.Reusable target; constructor <;> decide +kernel⟩

example : BootFile (withBank target ⟨0x80000000,2^40⟩) :=
  compatible.file (by kernel_rfl)

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem checked (wanted reserve : Option Nat) :
    Result (GF := GF) target wanted reserve (propose target wanted reserve) :=
  file.result

theorem external {dt : File} (ok : Raw.compatible target dt = true) (wanted reserve : Option Nat) :
    Result (GF := GF) dt wanted reserve (propose dt wanted reserve) :=
  BootFile.result (compatible.file ok)

theorem boot (ram : RamBank)
    (fits : deviceFits machine image (withBank target ram) pa fw hid (harts target) = true) :
    SupervisorSafety (GF := GF) image (withBank target ram) pa fw hid :=
  fromFamilyDevice template (template.layout ram) code.onBoard fits

theorem reset (ram : RamBank)
    (fits : stubFits machine image (withBank target ram) fw a (harts target) = true) :
    ResetSafety (GF := GF) image (withBank target ram) fw a :=
  fromFamilyStub template (template.layout ram) code.onBoard fits

run_cmd do
  for name in [``checked,``external,``boot,``reset] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.WidthProbe
