import Verification.M0.Regression.Common

/-! Move the memory tuple and the first CPU by resizing five properties
independently. Include both multi-byte lengths and a model occupying
just one aligned word. The test strings carry no device semantics. -/
namespace M0.ModelChecks
open Lean MachCSL M0.Regression M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "root_widths% " ca:num model:num power:num restart:num bus:num : term => do
  let raw := rawBytes dt2
  let field (pos len : Nat) :=
    let pad := Fdt.align4 len
    raw.extract pos (pos+4) ++ word len ++ raw.extract (pos+8) (pos+12) ++
      ByteArray.mk (Array.replicate (len-1) 97) ++ ByteArray.mk (Array.replicate (pad-len+1) 0)
  let body := field 96 ca.getNat ++ field 124 model.getNat ++
    raw.extract 156 220 ++ field 220 power.getNat ++
    raw.extract 248 312 ++ field 312 restart.getNat ++
    raw.extract 340 448 ++ field 448 bus.getNat
  let adjust (v : Nat) := word (v + body.size - (488-96))
  let bytes := raw.extract 0 4 ++ adjust dt2.size ++ raw.extract 8 12 ++
    adjust (Fdt.word dt2 12) ++ raw.extract 16 36 ++ adjust (Fdt.word dt2 36) ++
    raw.extract 40 96 ++ body ++ raw.extract 488 raw.size
  let file := MachCSL.Binary.File.pack bytes
  return fileExpr file

def moved : File := root_widths% 257 262 5 21 265
def shortModel : File := root_widths% 10 6 16 14 25

example : Runtime.discover moved = Runtime.discover dt2 := by decide +kernel
example : Runtime.discover shortModel = Runtime.discover dt2 := by decide +kernel
example : Geometry.DecodeRoute.offset moved = some 1272 := by kernel_rfl
example : Geometry.DecodeRoute.offset shortModel = some 528 := by kernel_rfl
example : Fdt.word moved 8 = Fdt.word dt2 8 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] moved := by decide +kernel

derive_boot shortModel as tinyChosen, tinyTables, tinyInitrd, tinyReady
derive_boot moved as chosen, tables, initrd, ready

regression_board (Regression.machineAt 2 64)

private def stub : Reset.Args := regression_stub 1 0x3e00

check_launch moved readyLayout at 0x83e00000 0x200000 1 via stub as boot, reset

end M0.ModelChecks
