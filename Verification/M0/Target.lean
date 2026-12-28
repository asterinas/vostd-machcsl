import Verification.M0.Platforms
import Verification.M0.DeviceTree

/-! Check an external M0_ARGS_DTB against the cached QEMU templates.
The selected file supplies no template proof or search proposals. -/
namespace M0.Target
open Lean MachCSL M0.Runtime
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

def dt : File := required_tree%

theorem supported : Platforms.SupportedDTB dt := by decide +kernel

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem supervisor (fits : LaunchConditions machine image dt pa fw hid) :
    SupervisorSafety (GF := GF) image dt pa fw hid :=
  Platforms.m0_boot_safe dt pa fw hid supported fits

theorem reset (fits : ResetConditions machine image dt fw a) :
    ResetSafety (GF := GF) image dt fw a :=
  Platforms.m0_reset_safe dt fw a supported fits

run_cmd do
  logInfo m!"Matched {← Inputs.treePath} to a verified layout. Enabled harts = {Reloc.Family.FromFile.harts dt}. Both entry proofs require launch conditions."

end M0.Target
