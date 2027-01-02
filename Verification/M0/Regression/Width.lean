import Verification.M0.Regression.Audit
import Verification.M0.Direct
import Verification.M0.Plan
import Verification.M0.Search.Virtual
import Verification.M0.Regression.Width.File

/-! Changing the width of a CPU property moves the following nodes.
The fixed patterns miss. Use the ordinary branch proof and structural
root searches, then reuse the resulting profile for independent inputs. -/
namespace M0.WidthProbe
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family FromFile M0.FileChecks
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

run_cmd branchBoot (mkIdent `target) (mkIdent `file)

theorem compatible : Cached fileCertificate ⟨fileISA,fileISA_valid⟩ :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩

theorem profile : Uniform image target :=
  .loop (c := fileCertificate) (p := ⟨fileISA,fileISA_valid⟩) compatible (by kernel_rfl)

noncomputable def template : Family.Template image target (harts target) :=
  ⟨fileCertificate,⟨by kernel_rfl,by kernel_rfl,by decide +kernel,by decide +kernel⟩⟩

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

run_cmd M0.Regression.audit [``checked,``external,``boot,``reset,``fileArgumentsExists,
  ``fileReservationsExists,``fileInitrdExists]

end M0.WidthProbe
