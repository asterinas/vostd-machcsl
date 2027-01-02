import Verification.M0.Search.Structural
import Verification.M0.Regression.RelocatedSuffix

/-! Each call-site prologue covers arbitrary skipped sibling names.
Their sizes, children and properties may change independently. -/
namespace M0.SkipComparison
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
open M0.RelocatedSuffix (long)
open M0.Regression (rawBytes fileExpr nodeBytes word)
open M0.FileChecks (embedded)

local instance : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

/-- Insert one child at the end of the second visited root subtree.
The sample and the target can have different descendant trees. -/
private def insert (dt : File) (pos : Nat) (extra : ByteArray) : File :=
  let bytes := rawBytes dt
  let f := Binary.File.pack (bytes.extract 0 pos ++ extra ++ bytes.extract pos dt.size)
  Edit.write (Edit.write (Edit.write f 4 4 f.size)
    12 4 (Fdt.word dt 12 + extra.size)) 36 4 (Fdt.word dt 36 + extra.size)

elab "extra_child% " src:ident : term => do
  let dt ← embedded src
  let some doc := Fdt.Format.decode dt | throwError "Missing tree"
  let some devices := (Fdt.Format.Library.report doc "chosen").calls[1]?
    | throwError "Missing devices"
  return fileExpr (insert dt devices.stop (nodeBytes "uart" ByteArray.empty))

def enlarged : File := extra_child% M0.StructureSuffix.target

-- The sample has an additional child and a trailing root NOP. The
-- launch target drops the child and moves every subsequent node.
elab "sample_tail%" : term => do
  return fileExpr (insert enlarged (Opening.limit enlarged - 8) (word 4))

def sample : File := sample_tail%

derive_chosen sample as search
derive_initrd sample as collect
derive_reservations sample as tables
derive_cpus sample as processors

def site := Success.arguments
def sp := site.stack
def cur := site.cursor
-- The standalone diagnostic checks inspect an actual child cursor.
-- Production argument proofs stop earlier and derive that cursor.
elab "inspect_opening%" : term => do
  match FindNext.proposeOpening image sample site (min 512 (Fdt.word sample 36)) with
  | .ok x => return toExpr x
  | .error msg => throwError "{msg}"

def opening : Opening := inspect_opening%
def library := search.args
theorem checked : opening.checked = true := by kernel_rfl

def selected (dt : File) (j : Nat) :=
  Fdt.cstr dt (j+4) (Opening.limit dt-(j+4)) == some (Fdt.ascii "cpus")

def accepted (dt : File) := opening.accepts site image dt (scanMask dt)
def scan (dt : File) :=
  library.scan site image dt (scanMask dt) (Opening.limit dt) (opening.first dt) (selected dt)

theorem acceptedLong : accepted long = true := by kernel_rfl
theorem routeLong : scan long = some (268,1020,1) := by kernel_rfl

end M0.SkipComparison
