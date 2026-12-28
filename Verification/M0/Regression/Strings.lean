import Verification.M0.Regression.Common

/-! Launch checks for a DTB with a larger strings table. The device tree
has two distinct copies of the interrupts-extended key, a new preceding
property and padding beyond the last string. -/
namespace M0.StringChecks
open Lean MachCSL M0.Regression M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "extra_property%" : term => do
  let raw := rawBytes dt2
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
  return fileExpr file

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

regression_board (Regression.machineAt 2 64)

private def stub : Reset.Args := regression_stub 1 0x3e00

check_launch extended readyLayout at 0x83e00000 0x200000 1 via stub as boot, reset

end M0.StringChecks
