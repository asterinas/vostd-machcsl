import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Insert a gap between the terminator of the reservation map and
the structure block. Move the root, memory tuple, CPU iterator and all
following nodes without changing their own layout. -/
namespace M0.StructureChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "shift_structure% " amount:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let n := amount.getNat
  let start := Fdt.word dt2 8
  let names := Fdt.word dt2 12
  let bytes := raw.extract 0 4 ++ word (dt2.size+n) ++ word (start+n) ++ word (names+n) ++
    raw.extract 16 start ++ ByteArray.mk (Array.replicate n 0) ++ raw.extract start raw.size
  let file := MachCSL.Binary.File.pack bytes
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def moved : File := shift_structure% 104

example : Runtime.discover moved = Runtime.discover dt2 := by decide +kernel
example : Geometry.DecodeRoute.offset moved = some 648 := by kernel_rfl
example : Fdt.word moved 8 = 160 := by kernel_rfl
example : Fdt.word moved 36 = Fdt.word dt2 36 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] moved := by decide +kernel

derive_boot moved as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨2,⟨0x80000000,64 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image moved 0x83e00000 0x200000 1 :=
  boot_of_layout moved _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨1,0x3e00,Bare.base 0x00100513 (.addi 10 0 1),Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image moved 0x200000 stub :=
  reset_of_layout moved _ _ readyLayout (by decide +kernel)

end M0.StructureChecks
