import Verification.M0.Regression.Common

/-! Replace every child of /soc and change the parent properties.
The two files contain no PLIC, CLINT or virtio nodes. These checks
concern the boot-time lookups and do not model the devices. -/
namespace M0.SoCChecks
open Lean MachCSL M0.Regression M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "soc_children% " count:num : term => do
  let raw := rawBytes dt2
  let prop (key n : Nat) := word 3 ++ word 4 ++ word key ++ word n
  let mut body := prop 29 2 ++ prop 17 2 ++ word 3 ++ word 6 ++ word 6 ++
    "local".toUTF8 ++ ByteArray.mk #[0,0,0] ++ word 3 ++ word 0 ++ word 44
  for j in [:count.getNat] do
    let name := ("unit@" ++ toString (10+j)).toUTF8
    body := body ++ word 1 ++ name ++ ByteArray.mk #[0] ++ prop 217 (99+j) ++ word 2
  let strBase := 1944 + body.size + 12
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strBase+434) ++ raw.extract 8 12 ++
    word strBase ++ raw.extract 16 36 ++ word (strBase-56) ++ raw.extract 40 1944 ++ body ++
    raw.extract 4360 raw.size)
  return fileExpr file
def solo : File := soc_children% 1
def trio : File := soc_children% 3


example : Runtime.discover solo = Runtime.discover dt2 := by decide +kernel
example : Runtime.discover trio = Runtime.discover dt2 := by decide +kernel
example : (Family.Queries.names solo).map (·.suffixBlocks) = some 425 := by kernel_rfl
example : (Family.Queries.names trio).map (·.suffixBlocks) = some 663 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] trio := by decide +kernel

derive_boot solo as chosenOne, tablesOne, initrdOne, readyOne
derive_boot trio as chosen, tables, initrd, ready

regression_board (Regression.machineAt 2 64)

private def stub : Reset.Args := regression_stub 1 0x3e00

check_launch trio readyLayout at 0x83e00000 0x200000 1 via stub as boot, reset

end M0.SoCChecks
