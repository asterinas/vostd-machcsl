import Verification.M0.Regression.Common

/-! Keep the CPU list, remove all optional root devices following it
and move the memory node's unit address together with its RAM tuple.
The chosen node contains only a zero-length property. -/
namespace M0.CompactChecks
open Lean MachCSL M0.Regression M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "compact_tree% " width:num : term => do
  let raw := rawBytes dt1
  let len := width.getNat
  let prop := word 3 ++ word len ++ word 51 ++ ByteArray.mk (Array.replicate (Fdt.align4 len) 0)
  let chosen := raw.extract 1408 1420 ++ prop ++ word 2
  let strings := 1096 + chosen.size + 8
  let bytes := raw.extract 0 4 ++ word (strings+434) ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings-56) ++ raw.extract 40 503 ++
    "80100000".toUTF8 ++ raw.extract 511 548 ++ word 0x80100000 ++ word 0 ++ word 0x07f00000 ++
    raw.extract 560 1096 ++ chosen ++ raw.extract 3900 raw.size
  let file := MachCSL.Binary.File.pack bytes
  return fileExpr file

def compact : File := compact_tree% 0

private def bank : RamBank := ⟨0x80100000,127 * 2^20⟩
example : Runtime.discover compact = some ⟨bank,[0]⟩ := by kernel_rfl
example : Fdt.word compact 12 = 1132 := by kernel_rfl
example : (Family.Queries.names compact).map (·.devices.length) = some 0 := by kernel_rfl
example : (Family.Queries.names compact).map (·.following.length) = some 0 := by kernel_rfl

derive_boot compact as chosen, tables, initrd, ready

regression_board (Regression.machineAt 1 128)

private def stub : Reset.Args := regression_stub 0 0x7e00

check_launch compact readyLayout at 0x87e00000 0x100000 0 via stub as boot, reset

end M0.CompactChecks
