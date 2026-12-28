import Verification.M0.Regression.Common

/-! Change the length, count and order of /chosen properties.
In particular the first lookup can end with a name other than rng-seed.
Both reservation passes enter /soc at its new location. -/
namespace M0.ChosenChecks
open Lean MachCSL M0.Regression M0.ConfigChecks M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "chosen_variant% " more:num : term => do
  let raw := rawBytes dt1
  let prop (len key : Nat) := word 3 ++ word len ++ word key ++
    ByteArray.mk (Array.replicate (Fdt.align4 len) 0)
  let extras := word 3 ++ word 4 ++ word 217 ++ word 99 ++ prop 60 51
  let props := (if more.getNat == 0 then ByteArray.empty else extras) ++
    word 3 ++ word 25 ++ word 422 ++ "/soc/serial@10000000".toUTF8 ++ ByteArray.mk (Array.replicate 8 0)
  let strings := Fdt.word dt1 12 + props.size - 80
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strings+434) ++
    raw.extract 8 12 ++ word strings ++ raw.extract 16 36 ++ word (strings-56) ++
    raw.extract 40 1420 ++ props ++ raw.extract 1500 raw.size)
  return fileExpr file

def single : File := chosen_variant% 0
def several : File := chosen_variant% 1

example : Runtime.discover single = Runtime.discover dt1 := by decide +kernel
example : Runtime.discover several = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] several := by decide +kernel

derive_boot single as oneChosen, oneTables, oneInitrd, oneReady
derive_boot several as chosen, tables, initrd, ready

regression_board (Regression.machineAt 1 128)

private def stub : Reset.Args := regression_stub 0 0x7e00

check_launch several readyLayout at 0x87e00000 0x200000 0 via stub as supervisor, reset

end M0.ChosenChecks
