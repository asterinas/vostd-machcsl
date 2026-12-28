import Verification.M0.Regression.Common

/-! Three CPU slots with the same ELF. The first fixture drops the
fourth CPU, its core and two interrupt descriptors. The second uses
unequal property lengths and takes the other alignment branch. The
third changes the order of the PLIC properties and two strings while
preserving the references. The fixtures exercise the parser only. -/
namespace M0.LayoutChecks
open Lean MachCSL M0.Regression M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "three_slots% " first:num second:num reorder:num : term => do
  let a := first.getNat
  let b := second.getNat
  unless a ≤ 64 && b ≤ 64 do throwError "source properties contain only 64 bytes each"
  let raw := rawBytes dt4
  -- Keep every byte outside these two strings, the affected nameoff
  -- words and the reordered properties unchanged.
  let raw := if reorder.getNat == 0 then raw else
    raw.extract 0 4892 ++ raw.extract 4924 4952 ++ raw.extract 4892 4916 ++ word 267 ++
    raw.extract 4920 4924 ++ raw.extract 4952 4960 ++ word 278 ++ raw.extract 4964 5148 ++
    word 278 ++ raw.extract 5152 5567 ++ raw.extract 5587 5598 ++ raw.extract 5567 5587 ++
    raw.extract 5598 raw.size
  let extra := Fdt.align4 a + Fdt.align4 b
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (5174+extra) ++ raw.extract 8 12 ++
    word (4740+extra) ++ raw.extract 16 36 ++ word (4684+extra) ++ raw.extract 40 1824 ++
    raw.extract 2224 2348 ++ raw.extract 2380 4956 ++ word a ++
    raw.extract 4960 (4964+Fdt.align4 a) ++ raw.extract 5028 5144 ++ word b ++
    raw.extract 5148 (5152+Fdt.align4 b) ++ raw.extract 5216 raw.size)
  return fileExpr file

def three : File := three_slots% 48 48 0
def shifted : File := three_slots% 35 59 0
def reordered : File := three_slots% 35 59 1

example : Runtime.discover three = some ⟨⟨0x80000000,128 * 2^20⟩,[0,1,2]⟩ := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] three := by decide +kernel
example : Runtime.discover shifted = Runtime.discover three := by decide +kernel
private def nameResidue (dt : File) : Option Nat := do
  let x ← Family.Queries.names dt
  let p ← x.positions
  return (← p.siblings.getLast?).label.pos % 8
example : nameResidue three = some 4 := by kernel_rfl
example : nameResidue shifted = some 0 := by kernel_rfl
example : (Family.Queries.schedule shifted .reservations).sum + 8 =
    (Family.Queries.schedule three .reservations).sum := by kernel_rfl

example : Runtime.discover reordered = Runtime.discover three := by decide +kernel
example : (Family.Queries.schedule reordered .reservations).sum =
    (Family.Queries.schedule shifted .reservations).sum + 132 := by kernel_rfl

derive_boot three as chosen, tables, initrd, ready
derive_boot shifted as chosenShifted, tablesShifted, initrdShifted, shiftedReady
derive_boot reordered as chosenMoved, tablesMoved, initrdMoved, movedReady

regression_board (Regression.machineAt 3 128)

private def stub : Reset.Args := regression_stub 2 0x7e00

check_launch three readyLayout at 0x87e00000 0x200000 2 via stub as boot, reset
check_launch shifted shiftedReadyLayout at 0x87e00000 0x200000 2 via stub as boot_shifted, reset_shifted
check_launch reordered movedReadyLayout at 0x87e00000 0x200000 2 via stub as boot_reordered, reset_reordered

-- The header reader decodes an offset without trusting its contents.
-- Check the downstream match separately so the parser cannot hide a
-- missing check in either direction.
local instance : Stack.Window := Stack.Window.deep
private def nodes := (Family.Queries.names three).get (by kernel_rfl)
private def soc := nodes.positions.get (by kernel_rfl)
private def coord := (Family.Queries.bindings three nodes).get (by kernel_rfl)
private def atHeader : Cut :=
  ((toSoc three nodes).apply (Reservations.toChosen.piece.final.cut coord.normal)).get (by kernel_rfl)
private def headerResult (dt : File) :=
  (Family.Queries.Property.plan dt (Discover.data image dt)).apply atHeader

-- The first SoC field is #address-cells. Its suffix is a different
-- valid string, but the original proposal must fail on the edited file.
private def wrongKey := Family.Edit.put three 2387 30
private def overrun := Family.Edit.put three 2380 1
private def joined (dt : File) :=
  ((Family.Queries.Property.Utf8.visitAt 26864 image dt soc.fields[0]!.key).apply atHeader).isSome

example : joined three = true := by kernel_rfl
example : (headerResult overrun).isSome = false := by kernel_rfl
example : (headerResult wrongKey).map (·.model.regs.get 11) = some (.lit 30) := by kernel_rfl
example : joined wrongKey = false := by kernel_rfl
example : reserveFit overrun = false := by kernel_rfl

end M0.LayoutChecks
