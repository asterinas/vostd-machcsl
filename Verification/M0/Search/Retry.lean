import Verification.M0.Search.Structural
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Retry.Trace

/-! Use the same structural search record with its first observation cut
at the second call's cursor load. Both root scans now come from the input
document. The two matching suffixes retain their observation checks. -/
namespace M0.FileChecks.Structural
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries FindNext
open M0.Artifact (image)
open Fdt.Format Fdt.Format.Library
open RootFields
open private M0.FileChecks.Structural.first M0.FileChecks.Structural.second
  from Verification.M0.Search.Structural
local instance retryWindow : Stack.Window := .whole
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def Search.retryAccepts (s : Search) (dt : File) : Bool := Id.run do
  let some doc := decode dt .opaque | return false
  let r := report doc "chosen"
  let .found j := r.outcome | return false
  let some firstPos := r.firstChild | return false
  let some p := s.path.params dt j | return false
  return coversPrefix s.args firstPos Success.arguments image dt doc.hdr.stop j r.calls &&
    coversPrefix s.initrd firstPos Success.initrd image dt doc.hdr.stop j r.calls &&
    Success.holds s.path.args.shelf Success.arguments p BeforeRoot.saved true &&
    BeforeRoot.Retry.accepts s.path p (scanMask dt) image dt j

theorem Search.retryTrace (s : Search) {dt : File}
    (decoded : (Runtime.discover dt).isSome = true) (ok : s.retryAccepts dt = true) :
    ∃ n, argumentRun dt n := by
  obtain ⟨rs,read⟩ := Option.isSome_iff_exists.mp decoded
  unfold retryAccepts at ok
  split at ok <;> try cases ok
  rename_i doc head
  dsimp only at ok
  split at ok <;> try cases ok
  rename_i j found
  split at ok <;> try cases ok
  rename_i firstPos firstEq
  split at ok <;> try cases ok
  rename_i p hp
  change (_ && _ && _ && _) = true at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨left,right⟩,entry⟩,finish⟩ := ok
  have valid := decode_iff.mp head
  have first := M0.FileChecks.Structural.first
  have second := M0.FileChecks.Structural.second
  have fit := first.fitsFile valid
  have small : dt.size < 2^32 := by
    rw [←valid.constructor_checks.2]
    exact BitVec.isLt _
  have inside : Opening.limit dt ≤ dt.size := by
    have lim := Limits.of_header valid.head
    rw [show Opening.limit dt = doc.hdr.stop from lim.structureEnd.symm]
    exact lim.inside
  obtain ⟨pads,items⟩ := rootFields (target:=Fdt.ascii "chosen") valid read firstEq
  have front := rootPrefix valid read
  rw [front.afterName] at pads
  have pre := BeforeRoot.openRoot BeforeRoot.linked front.pads front.tag front.name
    front.room inside small entry
  exact BeforeRoot.Retry.trace front.pads front.tag front.name front.room inside small
    pads items fit (second.fitsFile valid) (argumentsSpace image dt) (initrdSpace image dt)
    pre (coversPrefix_sound first valid read found left)
    (coversPrefix_sound second valid read found right) s.code finish

open private M0.Runtime.Reloc.Family.Queries.FindNext.Success.firstShelf
  from M0.Certificates.Generation.FindChosen

/-- Generate the ordinary matched-call record, stopping at the second
cursor load. No root scan runs when constructing either observation. -/
def proposeRetry (dt : File) (budget : Nat := 4096) : Except String Success.MatchPath := do
  let some doc := decode dt .opaque | throw "Invalid device tree"
  let .found j := (report doc "chosen").outcome | throw "No chosen node"
  let span : Success.Span := ⟨j%8,min 512 (Opening.limit dt-j)⟩
  let some p := Opening.descriptorParams dt j span.alignment span.room | throw "Invalid chosen offsets"
  let a := Success.arguments
  let b := Success.initrd
  let d := Reloc.Args.data image dt
  let collect (site : SiteInfo) (slots : Success.Shelf) (stop : PAddr) (earliest : Nat := 0) :=
    Pattern.Observation.collect d p d.writable (Success.enter (span.window site) slots)
      budget (fun n pc => n ≥ earliest && pc == stop) (FindNext.project p)
  let left := M0.Runtime.Reloc.Family.Queries.FindNext.Success.firstShelf a BeforeRoot.saved
  -- The first occurrence belongs to the child being matched.
  let (childAt,_,_) ← collect a left BeforeRoot.setup
  let (n,book,mid) ← collect a left BeforeRoot.setup (childAt+1)
  let right := Success.callerShelf a.cursor b p mid
  let (k,rest,last) ← collect b right M0.Args.returnPC
  return ⟨span,⟨left,n,book,mid⟩,⟨right,k,rest,last⟩⟩

elab "retry_match% " src:ident : term => do
  match proposeRetry (← embedded src) with
  | .error msg => throwError "{msg}"
  | .ok path => return toExpr path

end M0.FileChecks.Structural
