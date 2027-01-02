import M0.DeviceTree.Format.RootProbe
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Link
import M0.Certificates.Family.Queries.FindNext.Opening.Sites

/-! Apply one decoded root property list at both linked argument call
sites. The initial argument frame follows from the fixed ELF separator
check and the document. Only the matched suffixes supply path-specific
machine code evidence. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open FindNext (Opening SiteInfo)
open FindNext.Success (MatchPath)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
local instance rootSearchWindow : Stack.Window := .whole

variable {dt : File} {doc : Document} {fill : Fill} {img : Image} {rs : Resources}
  {b : SiteInfo} {lib nextLib : FindNext.Library} {path : MatchPath}
  {params : File → Nat → Option Pattern.Params}

private def matchFields (lib nextLib : FindNext.Library)
    (b : SiteInfo) (img : Image) (dt : File) (path : MatchPath)
    (params : File → Nat → Option Pattern.Params) (fill : Fill) : Option Unit := do
  let doc ← decode dt fill
  let r := report doc "chosen"
  let .found j := r.outcome | none
  let first ← r.firstChild
  let start := bodyAt doc.hdr doc.tokens
  guard (coversPrefix lib first FindNext.Success.arguments img dt doc.hdr.stop j r.calls)
  guard (coversPrefix nextLib first b img dt doc.hdr.stop j r.calls)
  let p ← params dt j
  guard (FindNext.Success.holds path.args.shelf FindNext.Success.arguments p FindNext.RootFields.BeforeRoot.saved true)
  guard (FindNext.RootFields.accepts path FindNext.Success.arguments b p (scanMask dt) img dt start j)

def rootSearch (lib nextLib : FindNext.Library)
    (b : SiteInfo) (img : Image) (dt : File) (path : MatchPath)
    (params : File → Nat → Option Pattern.Params) (fill : Fill := .zero) : Bool :=
  (matchFields lib nextLib b img dt path params fill).isSome

theorem rootSearch_trace (left : Site FindNext.Success.arguments img) (right : Site b img)
    (argsSpace : FindNext.RootFields.Space (Reloc.Args.data img dt) FindNext.Success.arguments)
    (initrdSpace : FindNext.RootFields.Space (Reloc.Args.data img dt) b)
    (root : FindNext.RootFields.BeforeRoot.Linked img) (code : FindNext.RootFields.checked path FindNext.Success.arguments b = true)
    (hit : Runtime.discover dt = some rs)
    (ok : rootSearch lib nextLib b img dt path params fill = true) :
    ∃ n, Family.Trace (scanMask dt) (Reloc.Args.data img dt) Reloc.Args.Final
      (Reloc.Args.start dt) n := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  unfold matchFields at ok
  obtain ⟨doc,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try cases ok
  rename_i j found
  obtain ⟨first,firstEq,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,args,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,initrd,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,origin,last⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at origin args initrd last
  split at origin <;> try cases origin
  split at args <;> try cases args
  split at initrd <;> try cases initrd
  split at last <;> try cases last
  rename_i entry leftOK rightOK finish
  have valid := decode_iff.mp head
  obtain ⟨pads,items⟩ := rootFields (target:=ascii "chosen") valid hit firstEq
  have front := rootPrefix valid hit
  have inside : Opening.limit dt ≤ dt.size := by
    have lim := Limits.of_header valid.head
    rw [show Opening.limit dt = doc.hdr.stop from lim.structureEnd.symm]
    exact lim.inside
  have small : dt.size < 2^32 := by
    rw [←valid.constructor_checks.2]
    exact BitVec.isLt _
  have prologue := FindNext.RootFields.BeforeRoot.openRoot root front.pads front.tag front.name
    front.room inside small entry
  rw [←front.afterName] at prologue
  exact FindNext.RootFields.trace (p:=p) pads items (left.fitsFile valid) (right.fitsFile valid)
    argsSpace initrdSpace prologue
    (coversPrefix_sound left valid hit found leftOK)
    (coversPrefix_sound right valid hit found rightOK) code finish

end M0.Runtime.Fdt.Format.Library
