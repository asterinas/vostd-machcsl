import Verification.M0.Regression.Common

/-! Exercise both the zero-iteration exit from the root device loop
and an alternate device list. The first replacement node is empty.
The last node has neither the name nor the fields of the old flash. -/
namespace M0.RootChecks
open Lean MachCSL M0.Regression M0.ConfigChecks M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

elab "root_devices% " keep:num : term => do
  let raw := rawBytes dt1
  let devices := if keep.getNat == 0 then ByteArray.empty else
    nodeBytes "uart@10" ByteArray.empty ++ nodeBytes "other" (zeroField 4 60 ++ zeroField 12 6)
  let strings := Fdt.word dt1 12 - 312 + devices.size
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strings+434) ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings-56) ++ raw.extract 40 1096 ++
    devices ++ raw.extract 1408 raw.size)
  return fileExpr file

def noneBefore : File := root_devices% 0
def devices : File := root_devices% 1

example : Runtime.discover noneBefore = Runtime.discover dt1 := by decide +kernel
example : Runtime.discover devices = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] devices := by decide +kernel

derive_boot noneBefore as onlyChosen, onlyTables, onlyInitrd, onlyReady
derive_boot devices as chosen, tables, initrd, ready

regression_board (Regression.machineAt 1 128)

private def stub : Reset.Args := regression_stub 0 0x7e00

check_launch devices readyLayout at 0x87e00000 0x200000 0 via stub as supervisor, reset

end M0.RootChecks
