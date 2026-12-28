import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Keep the CPU list, remove all optional root devices following it
and move the memory node's unit address together with its RAM tuple.
The chosen node contains only a zero-length property. -/
namespace M0.CompactChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "compact_tree% " width:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let len := width.getNat
  let prop := word 3 ++ word len ++ word 51 ++ ByteArray.mk (Array.replicate (Fdt.align4 len) 0)
  let chosen := raw.extract 1408 1420 ++ prop ++ word 2
  let strings := 1096 + chosen.size + 8
  let bytes := raw.extract 0 4 ++ word (strings+434) ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings-56) ++ raw.extract 40 503 ++
    "80100000".toUTF8 ++ raw.extract 511 548 ++ word 0x80100000 ++ word 0 ++ word 0x07f00000 ++
    raw.extract 560 1096 ++ chosen ++ raw.extract 3900 raw.size
  let file := MachCSL.Binary.File.pack bytes
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def compact : File := compact_tree% 0

private def bank : RamBank := ⟨0x80100000,127 * 2^20⟩
example : Runtime.discover compact = some ⟨bank,[0]⟩ := by kernel_rfl
example : Fdt.word compact 12 = 1132 := by kernel_rfl
example : (Family.Queries.names compact).map (·.devices.length) = some 0 := by kernel_rfl
example : (Family.Queries.names compact).map (·.following.length) = some 0 := by kernel_rfl

derive_boot compact as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨1,⟨0x80000000,128 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image compact 0x87e00000 0x100000 0 :=
  boot_of_layout compact _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨0,0x7e00,Bare.base 0x00000513 (.addi 10 0 0),Bare.base 0x07e00597 (.auipc 11 0x7e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image compact 0x100000 stub :=
  reset_of_layout compact _ _ readyLayout (by decide +kernel)

end M0.CompactChecks
