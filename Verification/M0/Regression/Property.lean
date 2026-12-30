import Verification.M0.Search
import Verification.M0.Fixtures
import M0.Certificates.Family.Queries.Segments.Link

/-! Exercise the header and NUL scan at the first property of the RTC.
Point its name offset at different strings. These edits are local to
the call boundary and are never used to launch a kernel. -/
namespace M0.PropertyChecks
open MachCSL M0.Runtime M0.Runtime.Reloc M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
open Family.Queries

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

local instance : Stack.Window := Stack.Window.deep
private def nodes := (names dt1).get (by kernel_rfl)
private def coord := (bindings dt1 nodes).get (by kernel_rfl)
private def soc := nodes.positions.get (by kernel_rfl)
private def parent : Cut :=
  ((toSoc dt1 nodes).apply (Reservations.toChosen.piece.final.cut coord.normal)).get (by kernel_rfl)
private def child : Cut :=
  ((Property.Utf8.groupAt 26864 image dt1 (soc.fields.map PropertyInfo.key)).apply
    parent).get (by kernel_rfl)
private def start : Cut :=
  ((Property.Utf8.direct image dt1 (soc.siblings[0]!.enter true)).apply child).get (by kernel_rfl)
private def readName (file : File) (key : String) : Option Cut :=
  (Property.Name.throughNul file (Discover.data image file) (Fdt.ascii key)).apply start

private def nominal : File := Family.Edit.put dt1 1607 11
private def suffix : File := Family.Edit.put dt1 1607 12
private def pastEnd : File := Family.Edit.put dt1 1606 2

-- The suffix starts one byte later and ends at the same NUL.
private def result (dt : File) (key : String) (n : Nat) : Bool :=
  (readName dt key).any fun c =>
    c.pc == Node.Name.found && decide (c.model.regs.get 12 = .lit (Node.Name.count n)) &&
    decide (c.model.regs.get 13 = .ptr (BitVec.ofNat 64 (Fdt.word dt 12 + 267 + 19)))

example : result nominal "interrupts-extended" 19 = true := by kernel_rfl
example : result suffix "nterrupts-extended" 18 = true := by kernel_rfl
example : (readName suffix "interrupts-extended").isSome = false := by kernel_rfl
example : (readName pastEnd "interrupts-extended").isSome = false := by kernel_rfl

-- Infer the name and execution length from the live cursor. An
-- intermediate cut cannot use a segment ending beyond its budget.
private def inferred (dt : File) (budget : Nat) (mask := Family.scanMask dt) :=
  let rule := Segments.names dt (Discover.data image dt) (mask := mask)
  match rule.fit start.pc start.model budget with
  | .within n _ => some n
  | _ => none

example : (inferred nominal 46) = some 46 := by kernel_rfl
example : (inferred suffix 46) = some 44 := by kernel_rfl
example : (inferred nominal 45).isSome = false := by kernel_rfl
example : (inferred pastEnd 46).isSome = false := by kernel_rfl

-- Guard the header and terminating byte independently of the ordinary
-- traversal mask. The first byte after NUL is never consumed.
example : inferred nominal 46 (Family.probeMask nominal) = some 46 := by kernel_rfl
example : inferred nominal 46 ⟨⟨1607,1⟩,[]⟩ = none := by kernel_rfl
example : inferred nominal 46 ⟨⟨4194,1⟩,[]⟩ = none := by kernel_rfl
example : inferred nominal 46 ⟨⟨4195,1⟩,[]⟩ = some 46 := by kernel_rfl

-- Duplicate the name at each possible byte alignment. These copies
-- overwrite other strings and are used only at this call boundary.
private def relocated (r : Fin 8) : File :=
  let offset := 292 + r.val
  let src := Family.Edit.put dt1 1607 (offset-256)
  (List.range 20).foldl (fun dt i =>
    Family.Edit.put dt (3908+offset + i) (dt1.byte (4175 + i))) src

private def returns (dt : File) (pos : Nat) :=
  ((Property.Utf8.visit image dt (irq pos)).apply start).any fun t =>
    t.pc == (rv_pc% M0.KA.skipNode [90]) &&
    (t.cells.find? (·.pos == 26888)).any fun c => c.value == .ptr (BitVec.ofNat 64 pos)

example : ∀ r : Fin 8, returns (relocated r) (4200+r.val) = true := by decide +kernel
example : returns nominal 4176 = false := by kernel_rfl

-- The shorter suffix also completes the UTF-8 check, without a
-- precomputed instruction proof for this key.
example : ((Property.Utf8.visit image suffix ⟨4176,Fdt.ascii "nterrupts-extended"⟩).apply start).isSome =
    true := by kernel_rfl

end M0.PropertyChecks
