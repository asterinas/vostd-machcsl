import M0.DeviceTree.Format.Endpoint
import M0.Certificates.Family.Queries.FindNext.Success.Link

/-! Both compiled /chosen searches use the same completed sibling list
and the same matching child. Each caller may have a different stack
site and comparison library. The matching path still checks the real
ELF observations and argument result. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

namespace Library

variable {target : Name} {v : Visit} {vs : List Visit} {leading : Bool}

local instance successWindow : Stack.Window := .whole

variable {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources} {select : Nat → Bool}

variable {o : Outcome} {g : Gap}

variable {b : FindNext.SiteInfo} {nextLib : FindNext.Library}
  {path : FindNext.Success.MatchPath} {params : File → Nat → Option Pattern.Params}

/-- Validate the first-child cursor and every skipped sibling in one
caller's stack window. An immediate match has no comparison obligations. -/
def coversPrefix [Stack.Window] (lib : FindNext.Library) (x : FindNext.Opening)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (limit j : Nat) (calls : List Visit)
    (name : String := "chosen") : Bool :=
  match calls.getLast? with
  | none => x.first dt == j
  | some _ =>
    calls.head?.map Visit.pos == some (x.first dt) && supports lib a img dt (ascii name) limit calls

theorem coversPrefix_sound [Stack.Window] {lib : FindNext.Library} {name : String}
    (site : Site a img) (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (found : (report doc name).outcome = .found j)
    (ok : coversPrefix lib x a img dt doc.hdr.stop j (report doc name).calls name = true) :
    FindNext.Success.Prefix a img dt (scanMask dt) (FindNext.Opening.limit dt) (x.first dt) j := by
  unfold coversPrefix at ok
  split at ok
  · rw [←beq_iff_eq.mp ok]
    exact .here
  rename_i v last
  obtain ⟨anchor,paths⟩ := Bool.and_eq_true_iff.mp ok
  have contact : After doc (ascii name) v (report doc name).outcome :=
    (observed valid (ascii name)).follows _ last
  rw [found] at contact
  obtain ⟨pos,tag,room,_⟩ := contact.found valid hit
  subst j
  have scan := scan_last (name:=name) (x:=x) valid hit last (beq_iff_eq.mp anchor) paths
  have limit : FindNext.Opening.limit dt = doc.hdr.stop :=
    (Limits.of_header valid.head).structureEnd.symm
  exact .skipped (FindNext.Library.sound scan).1 (site.fitsFile valid) tag (by omega)

private def checkPrefix (lib nextLib : FindNext.Library) (x : FindNext.Opening)
    (a b : FindNext.SiteInfo) (img : Image) (dt : File) (limit j : Nat) (calls : List Visit) : Bool :=
  x.accepts a img dt (scanMask dt) && coversPrefix lib x a img dt limit j calls &&
    coversPrefix nextLib x b img dt limit j calls

private def checkMatch (lib nextLib : FindNext.Library) (x : FindNext.Opening)
    (a b : FindNext.SiteInfo) (img : Image) (dt : File) (path : FindNext.Success.MatchPath)
    (params : File → Nat → Option Pattern.Params) (fill : Fill) : Option Unit := do
  let doc ← decode dt fill
  let r := report doc "chosen"
  let .found j := r.outcome | none
  guard (checkPrefix lib nextLib x a b img dt doc.hdr.stop j r.calls)
  let p ← params dt j
  guard (path.accepts a b p (scanMask dt) img dt x j)

/-- Parse the document once, then use its direct lookup to validate
the comparison observations at both call sites. -/
def success (lib nextLib : FindNext.Library) (x : FindNext.Opening)
    (a b : FindNext.SiteInfo) (img : Image) (dt : File) (path : FindNext.Success.MatchPath)
    (params : File → Nat → Option Pattern.Params) (fill : Fill := .zero) : Bool :=
  (checkMatch lib nextLib x a b img dt path params fill).isSome

theorem success_trace (first : Site a img) (second : Site b img)
    (root : x.checked = true) (code : path.checked a b = true)
    (hit : Runtime.discover dt = some rs)
    (ok : success lib nextLib x a b img dt path params fill = true) :
    ∃ n, Family.Trace (scanMask dt) (Reloc.Args.data img dt) Reloc.Args.Final
      (Reloc.Args.start dt) n := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
  unfold checkMatch at ok
  obtain ⟨doc,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try cases ok
  rename_i j found
  obtain ⟨_,steps,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,_,accept⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at steps accept
  split at steps <;> try cases steps
  split at accept <;> try cases accept
  rename_i prefixOK finalOK
  simp only [checkPrefix,Bool.and_eq_true] at prefixOK
  obtain ⟨⟨start,steps⟩,later⟩ := prefixOK
  have valid := decode_iff.mp head
  exact path.trace (p := p) root start (coversPrefix_sound first valid hit found steps)
    (coversPrefix_sound second valid hit found later) code finalOK

/-- A single-file argument proof is obtained by discharging the
guard reflexively. The guarded result above also supports reuse. -/
theorem success_verified (first : Site a img) (second : Site b img)
    (root : x.checked = true) (code : path.checked a b = true)
    (hit : Runtime.discover dt = some rs)
    (ok : success lib nextLib x a b img dt path params fill = true) :
    ∃ n, Reloc.Args.Verified img dt n := by
  obtain ⟨n,run⟩ := success_trace first second root code hit ok
  exact ⟨n,Family.Compatible.assemble ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩ run⟩

end Library

end M0.Runtime.Fdt.Format
