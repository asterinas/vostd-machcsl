import M0.Runtime.Format.Boot
import Verification.M0.Format.Link
import Verification.M0.Launch

/-! A checked source or target file supports both entry contracts through
the first formatter branch, with the original launch assumptions. -/
namespace M0.FileChecks.BootFile
open MachCSL M0.Runtime M0.Artifact

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {dt : File} {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem supervisorTag (file : BootFile dt) (ok : LaunchConditions machine image dt pa fw hid) :
    ∃ s : Selection machine dt pa fw hid,
      s.input.reachesTag (GF := GF) s.index image (s.input.supervisorTo s.index image) := by
  obtain ⟨s,elf,stub,geo⟩ := ok
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  exact ⟨s,s.input.supervisorTag s.index c code.onBoard formatter elf geo stub⟩

theorem resetTag (file : BootFile dt) (ok : ResetConditions machine image dt fw a) :
    ∃ s : Selection machine dt a.blob fw a.hid.toNat,
      s.input.reachesTag (GF := GF) s.index image (s.input.bootTo s.index a image) := by
  obtain ⟨s,args,elf,geo⟩ := ok
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  exact ⟨s,s.input.bootTag s.index c code.onBoard formatter elf geo a args⟩

run_cmd do
  for (old, current) in [(``supervisor,``supervisorTag),(``reset,``resetTag)] do
    let allowed ← Lean.collectAxioms old
    let extra := (← Lean.collectAxioms current).filter fun n => !allowed.contains n
    unless extra.isEmpty do throwError "{current} added dependencies {extra}"

end M0.FileChecks.BootFile
