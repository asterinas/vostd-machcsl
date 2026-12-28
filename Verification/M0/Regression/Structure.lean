import Verification.M0.Regression.Common

/-! Insert a gap between the terminator of the reservation map and
the structure block. Move the root, memory tuple, CPU iterator and all
following nodes without changing their own layout. -/
namespace M0.StructureChecks
open Lean MachCSL M0.Regression M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "shift_structure% " amount:num : term => do
  let raw := rawBytes dt2
  let n := amount.getNat
  let start := Fdt.word dt2 8
  let names := Fdt.word dt2 12
  let bytes := raw.extract 0 4 ++ word (dt2.size+n) ++ word (start+n) ++ word (names+n) ++
    raw.extract 16 start ++ ByteArray.mk (Array.replicate n 0) ++ raw.extract start raw.size
  let file := MachCSL.Binary.File.pack bytes
  return fileExpr file

def moved : File := shift_structure% 104

example : Runtime.discover moved = Runtime.discover dt2 := by decide +kernel
example : Geometry.DecodeRoute.offset moved = some 648 := by kernel_rfl
example : Fdt.word moved 8 = 160 := by kernel_rfl
example : Fdt.word moved 36 = Fdt.word dt2 36 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] moved := by decide +kernel

derive_boot moved as chosen, tables, initrd, ready

regression_board (Regression.machineAt 2 64)

private def stub : Reset.Args := regression_stub 1 0x3e00

check_launch moved readyLayout at 0x83e00000 0x200000 1 via stub as boot, reset

end M0.StructureChecks
