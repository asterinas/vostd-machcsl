import M0.DeviceTree.Format.RootFields
import M0.Certificates.Family.Queries.FindNext.Success.Call

/-! Use the checked root token report at any direct component. The matched
reader validates its own caller ABI and output words. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family M0.Runtime.Reloc.Family.Queries

variable [Stack.Window] {a : FindNext.SiteInfo} {img : Image} {dt : File} {rs : Resources}
  {lib : FindNext.Library} {fill : Fill} {name : String}
  {params : File → Nat → Nat → Option Pattern.Params} {test : Pattern.Params → Nat → Nat → Nat → Bool}

private def readComponent (lib : FindNext.Library)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (name : String) (fill : Fill)
    (params : File → Nat → Nat → Option Pattern.Params) (test : Pattern.Params → Nat → Nat → Nat → Bool) :
    Option Unit := do
  let doc ← decode dt fill
  let r := report doc name
  let .found j := r.outcome | none
  let first ← r.firstChild
  let fields := fieldsAt doc.tokens
  guard (coversPrefix lib first a img dt doc.hdr.stop j r.calls name)
  let p ← params dt j fields
  guard (test p (bodyAt doc.hdr doc.tokens) fields j)

def component (lib : FindNext.Library)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (name : String) (fill : Fill)
    (params : File → Nat → Nat → Option Pattern.Params) (test : Pattern.Params → Nat → Nat → Nat → Bool) : Bool :=
  (readComponent lib a img dt name fill params test).isSome

theorem component_sound (abi : Site a img) (hit : Runtime.discover dt = some rs)
    (ok : component lib a img dt name fill params test = true) :
    ∃ body fields j p, FindNext.Success.Origin a img dt (scanMask dt)
      (FindNext.Opening.limit dt) body fields j ∧ test p body fields j = true := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  unfold readComponent at ok
  obtain ⟨doc,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try cases ok
  rename_i j found
  obtain ⟨first,firstEq,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,steps,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,_,final⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at steps final
  split at steps <;> try cases steps
  split at final <;> try cases final
  have valid := decode_iff.mp head
  obtain ⟨pads,fields⟩ := rootFields (target:=ascii name) valid hit firstEq
  exact ⟨_,_,j,p,⟨abi.fitsFile valid,pads,_,fields,
    coversPrefix_sound (lib:=lib) (first:=first) (name:=name) abi valid hit found
      (by assumption)⟩,by assumption⟩

end M0.Runtime.Fdt.Format.Library
