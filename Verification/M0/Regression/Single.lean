import Verification.M0.Regression.NoMap

/-! Reuse the one-slot proof without a status assumption. A disabled
slot cannot be selected at either entry point. -/
namespace M0.NoMap
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Feature M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

private def pos := (Canonical.offsets target).headD 0

theorem profile : Uniform M0.Artifact.image target :=
  .single (c := verifiedCertificate) (i := pos) cached (by kernel_rfl) (by kernel_rfl)

theorem allStatuses {dt : File} (ok : Raw.compatible target dt = true) : BootFile dt :=
  profile.instantiate ok

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem external {dt : File} (ok : Raw.compatible target dt = true)
    (wanted reserve : Option Nat) :
    Result (GF := GF) dt wanted reserve (propose dt wanted reserve) :=
  (allStatuses ok).result

private def inactive : File := paint target pos false

example : BootFile inactive := allStatuses (by kernel_rfl)
example : (propose inactive).map (fun p => (p.resources.ids,p.supervisor,p.reset)) =
    some ([],none,none) := by kernel_rfl

run_cmd do
  let deps ← Lean.collectAxioms ``external
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "Status transfer added proof dependencies {extra}"

end M0.NoMap
