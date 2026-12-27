import M0.Safety.Universal
import Verification.M0.Boot

/-! Launch an independently supplied file with the selected tree as template. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem uniform : Family.Uniform image dt :=
  ⟨ready,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩

theorem layouts : VerifiedLayouts image [dt] := VerifiedLayouts.cons uniform .nil

abbrev SupportedDTB := Runtime.SupportedDTB [dt]

/-- Simultaneous RAM, timebase, ID and status edits preserve support. -/
theorem configured (ram : RamBank) (settings : List (Family.Setting dt)) (enabled : Nat → Bool) :
    SupportedDTB (Family.configure dt ram settings enabled) :=
  layouts.configured (.head _) (by decide +kernel) ram settings enabled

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

end M0.FileChecks
