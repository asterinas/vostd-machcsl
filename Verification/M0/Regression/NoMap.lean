import Verification.M0.Regression.Audit
import Verification.M0.Plan
import Verification.M0.Derive
import Verification.M0.Search.Virtual
import Verification.M0.Regression.NoMap.File

/-! Without a cpu-map the probe's two branches need not meet at a
common symbolic state. Check the executed branch and transfer that
proof across edits preserving the CPU status bytes. -/
namespace M0.NoMap
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

verify_source target as verified, profile

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem launch (wanted reserve : Option Nat) :
    Result (GF := GF) target wanted reserve (propose target wanted reserve) :=
  verified.result

/-- No file inspection, CPU count or parser premise is required to
construct the result. A successful choice still requires a covering board. -/
theorem edited (ram : RamBank) (xs : List (Setting target))
    (ys : List (Payloads.Update target)) (wanted reserve : Option Nat) :
    let dt := Payloads.patch (Setting.applyAll ram xs) ys
    Result (GF := GF) dt wanted reserve (propose dt wanted reserve) :=
  BootFile.result (profileFixed.edits (by decide +kernel) (by decide +kernel) ram xs ys)

run_cmd M0.Regression.audit [``launch,``edited,``profile,``verifiedArgumentsExists,
  ``verifiedReservationsExists,``verifiedInitrdExists,``verifiedValid]

end M0.NoMap
