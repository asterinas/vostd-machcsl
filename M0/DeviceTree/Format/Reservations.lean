import M0.DeviceTree.Format.Endpoint
import M0.Certificates.Family.Queries.FindNext.Reservations.Link

/-! A missing /reserved-memory lookup in Fdt::find_node also probes
/aliases. Both direct searches must walk to the root END_NODE. Their
comparison templates use different strings, result slots and cursors. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries

set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
local instance tablesWindow : Stack.Window := .whole

variable {dt : File} {doc : Document} {fill : Fill} {name : String}
  {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources}

def exhausted (lib : FindNext.Library) (x : FindNext.Opening)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (doc : Document) (name : String) : Bool :=
  let r := report doc name
  match r.calls.getLast? with
  | none => false
  | some _ =>
    decide (r.outcome = .missing) && r.calls.head?.map Visit.pos == some (x.first dt) &&
      supports lib a img dt (ascii name) doc.hdr.stop r.calls

theorem exhausted_walk
    (site : Site a img) (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (ok : exhausted lib x a img dt doc name = true) :
    FindNext.Reservations.Walk a img dt (scanMask dt) (FindNext.Opening.limit dt) (x.first dt) := by
  unfold exhausted at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i v last
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨missing,anchor⟩,paths⟩ := ok
  have follow : After doc (ascii name) v (report doc name).outcome :=
    (observed valid (ascii name)).follows _ last
  rw [missing] at follow
  obtain ⟨tail,bound⟩ := follow.missing valid hit
  have route := scan_last (name:=name) (x:=x) valid hit last anchor paths
  have limit : FindNext.Opening.limit dt = doc.hdr.stop :=
    (Limits.of_header valid.head).structureEnd.symm
  rw [←limit] at tail bound
  exact ⟨site.fitsFile valid,bound,_,_,_,(FindNext.Library.sound route).1,tail⟩

def reservations (left right : FindNext.Library) (img : Image) (dt : File)
    (path : FindNext.Reservations.Path) (fill : Fill := .zero) : Bool :=
  match decode dt fill with
  | none => false
  | some doc =>
    match FindNext.Reservations.parameters dt path.opening.room with
    | none => false
    | some p =>
      path.accepts img dt (scanMask dt) p &&
      exhausted left path.opening FindNext.Reservations.direct img dt doc "reserved-memory" &&
      exhausted right path.opening FindNext.Reservations.aliases img dt doc "aliases"

theorem reservations_trace {left right : FindNext.Library} {path : FindNext.Reservations.Path}
    (first : Site FindNext.Reservations.direct img)
    (second : Site FindNext.Reservations.aliases img)
    (code : path.checked = true) (hit : Runtime.discover dt = some rs)
    (ok : reservations left right img dt path fill = true) :
    ∃ n, @Family.Trace Stack.Window.deep (scanMask dt) (Discover.data img dt)
      (fun t => Reserve.empty t = true) (Reserve.start dt) n := by
  unfold reservations at ok
  split at ok <;> try contradiction
  rename_i doc head
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨accept,direct⟩,aliases⟩ := ok
  have valid := decode_iff.mp head
  exact path.trace (exhausted_walk first valid hit direct)
    (exhausted_walk second valid hit aliases) code accept

end M0.Runtime.Fdt.Format.Library
