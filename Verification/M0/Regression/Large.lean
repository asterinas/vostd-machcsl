import Verification.M0.Plan
import Verification.M0.Regression.Padded

/-! Exercise two branches of the planner on the same linked image.
An exact bound is available for the 4 MiB tree. A 1 GiB tree still
has a checked handoff even though the low-space test fails. -/
namespace M0.LargeChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)

set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

example : extended.size > windowBytes := by decide +kernel
example : LowSpace 1 extended.size := by decide +kernel
example : ¬ LowSpace 1 large.size := by decide +kernel
example : placement ram extended.size = 0xffbff000 := by kernel_rfl
example : (propose (padded (4*2^20) ⟨0x80000000,0x891000⟩)).map
    (fun p => (p.minimum,p.supervisor,p.reset)) = some (some 0x892000,none,none) := by kernel_rfl
example : (propose (padded (4*2^20) ⟨0x80000000,0x892000⟩)).map
    (fun p => (p.minimum,p.supervisor.isSome,p.reset.isSome)) =
      some (some 0x892000,true,true) := by kernel_rfl

private def board : MachineConfig := ⟨1,ram⟩
local instance : Board := ⟨board,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

private def resources : Resources := ⟨ram,[0]⟩
private def choice : DtbPlacement.Handoff := ⟨0xa0148000,0⟩

private theorem plan :
    propose large = some ⟨resources,0x200000,none,some choice,some choice⟩ := by kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem threshold : BankResult (GF := GF) extended ram 0x200000 0 0x892000 := by
  have ok := extendedReadyLayout.file.bank (GF := GF) (hid := 0) (fw := 0x200000)
    read_extended (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ok

theorem both :
    SupervisorSafety (GF := GF) image large 0xa0148000 0x200000 0 ∧
    ResetSafety (GF := GF) image large 0x200000 choice.firmware := by
  have checked := largeReadyLayout.file.result (GF := GF) (wanted := none) (reserve := none)
  rw [plan] at checked
  obtain ⟨_,_,_,host⟩ := checked
  obtain ⟨_,a,b⟩ := host (by decide +kernel)
  exact ⟨a.2,b.2.2.2⟩

end M0.LargeChecks
