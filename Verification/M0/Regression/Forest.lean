import Verification.M0.Regression.Common

/-! A device tree need not contain a /soc bus. Exercise the direct
root walk and a nested bus, including a child with no properties. -/
namespace M0.ForestChecks
open Lean MachCSL M0.Regression M0.ConfigChecks M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

elab "device_forest% " variant:num : term => do
  let raw := rawBytes dt1
  let data := zeroField 100 60
  let attrs := zeroField 4 60 ++ zeroField 12 6
  let extra := nodeBytes "uart" ByteArray.empty
  let props := raw.extract 1420 1500
  let body := match variant.getNat with
    | 0 => props ++ word 2 ++ nodeBytes "bus" data
    | 1 => props ++ word 2 ++
        nodeBytes "soc" (data ++ nodeBytes "unit" (attrs ++ nodeBytes "port@10" attrs ++ extra))
    | 2 => word 2 ++ nodeBytes "bus" (zeroField 156 60)
    | _ => zeroField 136 51 ++ word 2
  let strings := 1428 + body.size
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strings+434) ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings-56) ++ raw.extract 40 1420 ++
    body ++ raw.extract 3900 raw.size)
  return fileExpr file

def bus : File := device_forest% 0
def nested : File := device_forest% 1
def noProperties : File := device_forest% 2
def noDevicesAfter : File := device_forest% 3

example : Runtime.discover bus = Runtime.discover dt1 := by decide +kernel
example : Runtime.discover nested = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] nested := by decide +kernel

example : (Family.Queries.names noProperties).map (·.chosen.length) = some 0 := by kernel_rfl
example : (Family.Queries.names noDevicesAfter).map (·.following.length) = some 0 := by kernel_rfl

derive_boot noProperties as emptyChosen, emptyTables, emptyInitrd, emptyReady
derive_boot noDevicesAfter as lastChosen, lastTables, lastInitrd, lastReady
derive_boot bus as busChosen, busTables, busInitrd, busReady
derive_boot nested as chosen, tables, initrd, ready

regression_board (Regression.machineAt 1 128)

private def stub : Reset.Args := regression_stub 0 0x7e00

check_launch nested readyLayout at 0x87e00000 0x200000 0 via stub as supervisor, reset

end M0.ForestChecks
