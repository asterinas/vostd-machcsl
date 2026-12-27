import Verification.M0.Platforms

/-! Exercise both raw file transfer and construction with symbolic inputs.
Only two of the sixteen physical hart IDs have slots in this DTB. -/
namespace M0.PlatformChecks
open MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

private def bank : RamBank := ⟨0x80000000,8 * 2^30⟩
private def hw : MachineConfig := ⟨16,bank⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

private def variant : Option File := do
  let a ← Family.withId dt2 0 3
  let b ← Family.withId a 1 13
  let c ← Family.withStatus b 0 false
  let d ← Family.withTimebase c 12000000
  return Family.withBank d bank

def target := variant.get (by decide +kernel)
private def pa : PAddr := 0x27fe00000
private def first := (Feature.Canonical.offsets dt2).headD 0
private def invalid := Family.Edit.put target first 0x78
private def noneOn := (Family.withStatus target 1 false).get (by decide +kernel)
private def duplicate := (Family.withId dt2 0 1).get (by decide +kernel)

example : Runtime.discover target = some ⟨bank,[13]⟩ := by kernel_rfl
theorem supported : Platforms.SupportedDTB target := by decide +kernel
example : ¬ Platforms.SupportedDTB invalid := by
  decide +kernel
example : ¬ Platforms.SupportedDTB (Family.Edit.put target 0 0) := by
  decide +kernel

/-- Valid layout alone says nothing about whether a hart may boot. -/
example : Platforms.SupportedDTB noneOn := by decide +kernel
example : ¬ LaunchConditions machine image noneOn pa 0x200000 13 := by
  decide +kernel
example : ¬ LaunchConditions machine image target pa 0x200000 3 := by
  decide +kernel
example : ¬ LaunchConditions machine image duplicate 0x83e00000 0x200000 1 := by
  decide +kernel

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem sparse : SupervisorSafety (GF := GF) image target pa 0x200000 13 :=
  Platforms.m0_boot_safe target pa 0x200000 13 supported (by decide +kernel)

-- Move the start of the visible bank by 1 MiB inside the same board.
-- The firmware reservation shrinks by the same amount. The stub passes
-- hart 13 and the address of the DTB at the top of the visible bank.
private def visible : RamBank := ⟨0x80100000,63 * 2^20⟩
private def fields : List (Family.Setting dt2) :=
  [((Family.Slot.find dt2 1).get (by decide +kernel) |>.regField,13),
   ((Family.timebaseField dt2).get (by decide +kernel),12000000)]
private def useSlot (i : Nat) := i != first
private def moved := Family.configure dt2 visible fields useSlot
private def stub : Reset.Args :=
  ⟨13,0x3e00,Bare.base 0x00d00513 (.addi 10 0 13),Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl,rfl,rfl,rfl⟩

example : Runtime.discover moved = some ⟨visible,[13]⟩ := by kernel_rfl
theorem movedReset : ResetSafety (GF := GF) image moved 0x100000 stub :=
  Platforms.m0_reset_safe _ _ _ (Platforms.configured (.tail _ (.head _)) visible fields useSlot)
    (by decide +kernel)

end M0.PlatformChecks
