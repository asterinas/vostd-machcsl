import M0.DeviceTree.Format.Endpoint
import M0.Certificates.Family.Queries.FindNext.Success.Link

/-! Compare a successful structural report with the proved sibling
paths. A hit on the first child needs no sibling code. -/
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
def coversPrefix [Stack.Window] (lib : FindNext.Library) (first : Nat)
    (a : FindNext.SiteInfo) (img : Image) (dt : File) (limit j : Nat) (calls : List Visit)
    (name : String := "chosen") : Bool :=
  match calls.getLast? with
  | none => first == j
  | some _ =>
    calls.head?.map Visit.pos == some first && supports lib a img dt (ascii name) limit calls

theorem coversPrefix_sound [Stack.Window] {first : Nat} {lib : FindNext.Library} {name : String}
    (site : Site a img) (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (found : (report doc name).outcome = .found j)
    (ok : coversPrefix lib first a img dt doc.hdr.stop j (report doc name).calls name = true) :
    FindNext.Success.Prefix a img dt (scanMask dt) (FindNext.Opening.limit dt) first j := by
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
  have scan := scan_last (name:=name) (start:=first) valid hit last (beq_iff_eq.mp anchor) paths
  have limit : FindNext.Opening.limit dt = doc.hdr.stop :=
    (Limits.of_header valid.head).structureEnd.symm
  exact .skipped (FindNext.Library.sound scan).1 (site.fitsFile valid) tag (by omega)

end Library

end M0.Runtime.Fdt.Format
