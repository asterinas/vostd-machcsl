import M0.Safety.Payloads
import Verification.M0.Platforms

/-! A family of external DTBs with variable device data, including
the 32-byte random seed. The proof starts from the already compiled
one-slot template. It makes no validity claim about the peripherals. -/
namespace M0.PayloadChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks
open M0.Artifact (image code)
open Family

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

private theorem observed : Raw.compatible dt1 dt1 = true := by kernel_rfl
private theorem protectedFields : Payloads.protects dt1 = true := by kernel_rfl

example : (Payloads.fields dt1).length = 100 := by kernel_rfl
example : ((Payloads.fields dt1).map Hole.size).sum = 1513 := by kernel_rfl

def seed (v : Fin (256^32)) : Payloads.Update dt1 :=
  ⟨⟨1468,32⟩,by decide +kernel,by decide,by decide,v⟩

theorem read_seed (v : Fin (256^32)) :
    Fdt.be (Payloads.patch dt1 [seed v]) 1468 32 = v :=
  (seed v).read (dt := dt1) (by unfold Edit.packed; decide +kernel) rfl

theorem same_resources (xs : List (Payloads.Update dt1)) :
    Runtime.discover (Payloads.patch dt1 xs) = Runtime.discover dt1 :=
  Payloads.resources (Platforms.layouts dt1 (.head _)) observed protectedFields xs

-- The bytes immediately preceding the seed include the property length
-- and key offset. The ISA string and memory cell count stay visible too.
example : ¬ Platforms.SupportedDTB (Edit.put dt1 1463 31) := by decide +kernel
example : ¬ Platforms.SupportedDTB (Edit.put dt1 1467 0xff) := by decide +kernel
example : ¬ Platforms.SupportedDTB (Edit.put dt1 768 0x78) := by decide +kernel
example : ¬ Platforms.SupportedDTB (Edit.put dt1 79 1) := by decide +kernel
example : Platforms.SupportedDTB (Edit.put dt1 739 0x80) := by decide +kernel
example : Platforms.SupportedDTB (Edit.put dt1 755 0x40) := by decide +kernel
example : Platforms.SupportedDTB (Edit.put dt1 1468 0x78) := by decide +kernel
example : Platforms.SupportedDTB (Edit.put dt1 1640 0x78) := by decide +kernel

private def hw : MachineConfig := ⟨1,⟨0x80000000,128 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

private def stub : Reset.Args :=
  ⟨0,0x7e00,Bare.base 0x00000513 (.addi 10 0 0),Bare.base 0x07e00597 (.auipc 11 0x7e00),
    rfl,rfl,rfl,rfl⟩

theorem supervisor (xs : List (Payloads.Update dt1)) :
    SupervisorSafety (GF := GF) image (Payloads.patch dt1 xs) 0x87e00000 0x200000 0 :=
  Platforms.layouts.supervisor_patched code.onBoard (.head _) observed protectedFields
    (by decide +kernel) xs

theorem reset (xs : List (Payloads.Update dt1)) :
    ResetSafety (GF := GF) image (Payloads.patch dt1 xs) 0x200000 stub :=
  Platforms.layouts.reset_patched code.onBoard (.head _) observed protectedFields
    (by decide +kernel) xs

end M0.PayloadChecks
