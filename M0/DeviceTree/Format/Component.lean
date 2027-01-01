import M0.DeviceTree.Format.Success

/-! Use the checked root token report at any direct component. The matched
reader validates its own caller ABI and output words. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family M0.Runtime.Reloc.Family.Queries

variable [Stack.Window] {a : FindNext.SiteInfo} {img : Image} {dt : File} {rs : Resources}
  {lib : FindNext.Library} {x : FindNext.Opening} {fill : Fill} {name : String}
  {params : File → Nat → Option Pattern.Params} {test : Pattern.Params → Nat → Bool}

private def readComponent (lib : FindNext.Library) (x : FindNext.Opening)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (name : String) (fill : Fill)
    (params : File → Nat → Option Pattern.Params) (test : Pattern.Params → Nat → Bool) :
    Option Unit := do
  let doc ← decode dt fill
  let r := report doc name
  let .found j := r.outcome | none
  guard (coversPrefix lib x a img dt doc.hdr.stop j r.calls name)
  let p ← params dt j
  guard (test p j)

def component (lib : FindNext.Library) (x : FindNext.Opening)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (name : String) (fill : Fill)
    (params : File → Nat → Option Pattern.Params) (test : Pattern.Params → Nat → Bool) : Bool :=
  (readComponent lib x a img dt name fill params test).isSome

theorem component_sound (abi : Site a img) (hit : Runtime.discover dt = some rs)
    (ok : component lib x a img dt name fill params test = true) :
    ∃ j p, FindNext.Success.Prefix a img dt (scanMask dt) (FindNext.Opening.limit dt) (x.first dt) j ∧
      test p j = true := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  unfold readComponent at ok
  obtain ⟨doc,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try cases ok
  rename_i j found
  obtain ⟨_,steps,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,_,final⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at steps final
  split at steps <;> try cases steps
  split at final <;> try cases final
  exact ⟨j,p,coversPrefix_sound (lib:=lib) (x:=x) (name:=name) abi (decode_iff.mp head) hit found
    (by assumption),by assumption⟩

end M0.Runtime.Fdt.Format.Library
