import M0.Safety.Requirements
import Verification.M0.Layout
import Verification.M0.Memory

/-! Boot the linked image from independent raw files or cached layouts.
The parser proof and the hardware test can be discharged separately.
An exact placement search can be used instead of the sufficient RAM
threshold. Both yield the original machine-level postconditions. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family DtbPlacement
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Evidence needed for a launch, independent of the board, firmware
reservation, physical address and selected CPU. -/
abbrev BootFile (dt : File) : Prop := Family.Certifies image dt

variable {dt : File} {r : Resources} {fw hid : Nat} {pa : PAddr}
    {a : Reset.Args} {s : Handoff} {wanted : Option Nat}

theorem BootFile.of_ready {p : Feature.Plan} (h : FromFile.Ready image dt p) :
    BootFile dt := by
  intro r read _
  rw [← FromFile.harts_eq read]
  exact ⟨h.certificate.forSource⟩

theorem LayoutFits.file (ok : LayoutFits dt) : BootFile dt :=
  BootFile.of_ready ok.ready

theorem BootFile.of_profile {src : File} (u : Uniform image src)
    (ok : Raw.compatible src dt = true) : BootFile dt :=
  u.instantiate ok

theorem BootFile.reuse {templates : List File}
    (layouts : VerifiedLayouts image templates)
    (ok : Runtime.SupportedDTB templates dt) : BootFile dt := by
  obtain ⟨src,mem,agree⟩ := List.any_eq_true.mp ok
  exact BootFile.of_profile (layouts src mem) agree

/-- Try the cached profiles first. The second disjunct checks a new
layout against the program, with no prescribed list of CPU counts. -/
def Accepted (templates : List File) (dt : File) :=
  Runtime.SupportedDTB templates dt ∨ LayoutFits dt

instance (templates : List File) (dt : File) : Decidable (Accepted templates dt) := by
  unfold Accepted
  infer_instance

theorem Accepted.file {templates : List File} (ok : Accepted templates dt)
    (layouts : VerifiedLayouts image templates) : BootFile dt :=
  ok.elim (BootFile.reuse layouts) LayoutFits.file

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

namespace BootFile

theorem supervisor (file : BootFile dt) (ok : LaunchConditions machine image dt pa fw hid) :
    SupervisorSafety (GF := GF) image dt pa fw hid := by
  obtain ⟨s,elf,stub,geo⟩ := ok
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  exact ⟨s,s.input.supervisorCertified s.index c code.onBoard elf stub geo⟩

theorem reset (file : BootFile dt) (ok : ResetConditions machine image dt fw a) :
    ResetSafety (GF := GF) image dt fw a := by
  obtain ⟨s,args,elf,geo⟩ := ok
  obtain ⟨c⟩ := file _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)
  exact ⟨s,s.input.bootCertified s.index c a args code.onBoard elf geo⟩

/-- Any input layout with enough RAM admits these concrete placements.
No CPU table, slot count or slot encoding is required. -/
theorem memory (file : BootFile dt) (read : Runtime.discover dt = some r)
    (usable : Usable machine r fw hid) (len : dt.size + 4096 ≤ windowBytes) :
    SupervisorSafety (GF := GF) image dt (windowStart r.ram windowBytes) fw hid :=
  file.supervisor ((Resources.launch_iff read rfl).mpr (usable.fits (.decoded read) len))

theorem memory_reset (file : BootFile dt) (read : Runtime.discover dt = some r)
    (usable : Usable machine r fw hid) (len : dt.size + 4096 ≤ windowBytes) (small : hid < 2^11) :
    ResetSafety (GF := GF) image dt fw (firmwareFor r.ram hid) :=
  file.reset ((Resources.reset_iff read rfl).mpr (usable.reset (.decoded read) len small))

/-- Run the planner against the file's requirements. Its answer
applies on every board covering them, including ones with more RAM
or more physical harts. -/
theorem at_handoff (file : BootFile dt) (read : Runtime.discover dt = some r)
    (host : r.Covered machine) (hit : handoff r.required image dt fw wanted = some s) :
    SupervisorSafety (GF := GF) image dt s.pa fw s.hid :=
  file.supervisor ((Resources.launch_on read).mpr ⟨host,(handoff_ok hit).1⟩)

theorem at_reset (file : BootFile dt) (read : Runtime.discover dt = some r)
    (host : r.Covered machine) (hit : firmware r.required image dt fw wanted = some a) :
    ResetSafety (GF := GF) image dt fw a :=
  file.reset ((Resources.reset_on read).mpr ⟨host,(firmware_ok hit).1⟩)

end BootFile
end M0.FileChecks
