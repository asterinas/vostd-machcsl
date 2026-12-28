import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Launch checks for a DTB with a larger strings table. The device tree
has two distinct copies of the interrupts-extended key, a new preceding
property and padding beyond the last string. -/
namespace M0.StringChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "extra_property%" : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let string (s : String) := s.toUTF8 ++ ByteArray.mk #[0]
  let irq := string "interrupts-extended"
  let custom := string "vendor,feature-flags"
  let first := Fdt.word dt2 32
  let second := first + irq.size + custom.size
  let names := second + irq.size
  let padding := ByteArray.mk (Array.replicate 31 0)
  let inserted := word 3 ++ word 12 ++ word (first + irq.size) ++ word 1 ++ word 2 ++ word 3
  let strBase := Fdt.word dt2 12 + inserted.size
  let size := strBase + names + padding.size
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word size ++ raw.extract 8 12 ++
    word strBase ++ raw.extract 16 32 ++ word names ++ word (strBase-56) ++
    raw.extract 40 4044 ++ inserted ++ raw.extract 4044 4096 ++
    word first ++ raw.extract 4100 4252 ++ word second ++ raw.extract 4256 raw.size ++
    irq ++ custom ++ irq ++ padding)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def extended : File := extra_property%
example : Runtime.discover extended = Runtime.discover dt2 := by decide +kernel
example : Fdt.word extended 32 = 495 := by kernel_rfl
private def loc := ((Family.Queries.names extended).bind (·.positions)).get (by kernel_rfl)
example : (loc.siblings[12]!.fields[4]!.key.pos,loc.siblings[13]!.fields[0]!.key.pos) =
    (4830,4871) := by kernel_rfl
example : loc.siblings[12]!.fields.length = 9 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] extended := by decide +kernel

-- The final NUL must belong to the table. The file still contains
-- both the NUL and the trailing padding in this negative fixture.
private def truncated := Family.Edit.put extended 35 238
example : (Fdt.parse truncated).isSome = false := by kernel_rfl
example : reserveFit truncated = false := by kernel_rfl

derive_boot extended as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨2,⟨0x80000000,64 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image extended 0x83e00000 0x200000 1 :=
  boot_of_layout extended _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨1,0x3e00,Bare.base 0x00100513 (.addi 10 0 1),Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image extended 0x200000 stub :=
  reset_of_layout extended _ _ readyLayout (by decide +kernel)

end M0.StringChecks
