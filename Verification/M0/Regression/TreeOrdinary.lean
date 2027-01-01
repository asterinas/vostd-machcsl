import Verification.M0.Regression.SkipComparison

/-! One checked search prologue covers unseen names at both possible
word alignments. A real match, including a match after dropping a unit
suffix, cannot be used as a rejected sibling. -/
namespace M0.TreeOrdinary
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
open M0.RelocatedSuffix (long)
open M0.Regression (nodeBytes fileExpr)
open M0.SkipComparison (site library opening selected)

local instance treeOrdinaryWindow : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

open private M0.SkipComparison.insert from Verification.M0.Regression.SkipComparison

elab "insert_siblings% " pos:num ", " names:str : term => do
  let data := (names.getString.splitOn " ").foldl
    (fun bytes s => bytes ++ nodeBytes s ByteArray.empty) ByteArray.empty
  return fileExpr (M0.SkipComparison.insert long pos.getNat data)

-- Different lengths, different alignments and final-byte mismatches,
-- both with and without a unit-address part.
def assorted : File := insert_siblings% 268, "p choseX bus@1 choseZ@2"
-- The delimiter can be in a scalar prefix, in either half of a probe,
-- or beyond the last full vector. A bare 16-byte name uses the empty tail.
def probes : File := insert_siblings% 268, "abcdefghijklmnop x@0123456789abcdef abcde0123456789abcd@2 mnopqrstuvwxyza@a"
def late : File := insert_siblings% 268, "abcdefghijklmnoprstuvwxyzab@9876543210abcdef abcdefghijklmnopqr"
def longHit : File := insert_siblings% 268, "chosen@0123456789abcdef"

def hit : File := insert_siblings% 268, "chosen@2"

theorem singlePrologue : library.paths.length = 1 := by
  kernel_rfl

theorem moved : SkipComparison.scan assorted = some (332,1084,1) := by kernel_rfl

theorem throughNewNames :
    Chain site image assorted (scanMask assorted) (Opening.limit assorted)
      (opening.first assorted) 332 1084 1 ∧ selected assorted 332 = true :=
  Library.sound (lib:=library) moved

-- The structure report now suffices to recover all name reads and the
-- prologue of each comparison. The machine query must still match the ELF.
theorem probesChecked : SkipComparison.scan probes = some (384,1136,1) := by
  let doc := (Fdt.Format.decode probes).get (by kernel_rfl)
  have ok : Fdt.Format.Valid probes doc := Fdt.Format.decode_iff.mp (by unfold doc; kernel_rfl)
  have resources : Runtime.discover probes = some ((Runtime.discover probes).get (by kernel_rfl)) :=
    by kernel_rfl
  let call : Fdt.Format.Library.Visit := ⟨384,Fdt.ascii "cpus",1136,1⟩
  exact Fdt.Format.Library.route_scan (lib:=library) (x:=opening) (a:=site)
    (img:=image) (v:=call) (name:="chosen") ok resources (by unfold doc call; kernel_rfl)

theorem wrongKey : Fdt.Format.Library.ready library site image probes (Fdt.ascii "cpus") =
    false := by kernel_rfl

theorem secondProbe : SkipComparison.scan late = some (352,1104,1) := by kernel_rfl

theorem matchedLong : Fdt.Format.Library.query longHit "chosen" = some (.found 268) ∧
    SkipComparison.scan longHit = none := by constructor <;> kernel_rfl

theorem matched : Fdt.Format.Library.query hit "chosen" = some (.found 268) ∧
    SkipComparison.scan hit = none := by constructor <;> kernel_rfl

end M0.TreeOrdinary
