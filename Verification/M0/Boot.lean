import Verification.M0.Derive
import Verification.M0.Plan
import Verification.M0.DeviceTree

/-! Check a file-driven boot proof. The term elaborators split large
reductions into local equalities. No cut table is part of the interface. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.Queries

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

open M0.Artifact (image code)
def dt : File := required_tree%

verify_source dt as checkedFile, uniform

def plan : Option Proposal := launch_plan% dt

theorem plan_eq : propose dt = plan := by kernel_rfl

open Family.FromFile

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem planned : Result (GF := GF) dt none none plan := by
  rw [← plan_eq]
  exact checkedFile.result

theorem supervisor (fits : deviceFits machine image dt pa fw hid (harts dt) = true) :
    SupervisorSafety (GF := GF) image dt pa fw hid :=
  checkedFile.supervisor (LaunchConditions.iff.mpr fits)

theorem reset (fits : stubFits machine image dt fw a (harts dt) = true) :
    ResetSafety (GF := GF) image dt fw a :=
  checkedFile.reset (ResetConditions.iff.mpr fits)

end

end M0.FileChecks
