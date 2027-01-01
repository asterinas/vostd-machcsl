import M0.DeviceTree.Format.Follow
import M0.DeviceTree.Format.Run

/-! Select the final completed skip from the query itself. Its successor
is then determined without a hand-written offset or tag certificate. -/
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

local instance endpointWindow : Stack.Window := .whole

variable {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources} {select : Nat → Bool}

variable {o : Outcome} {g : Gap}

private theorem Sequence.admits_last {test : Visit → Bool}
    (seq : Sequence doc target vs) (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs)
    (accepted : vs.all test = true) (last : vs.getLast? = some v) :
    admits test (· == v.pos) vs = some v ∧ ∀ w rest, vs = w :: rest → w.pos ≤ v.pos := by
  induction vs with
  | nil => cases last
  | cons w tail ih =>
    obtain ⟨head,adj,seq⟩ := seq
    rw [List.all_cons,Bool.and_eq_true] at accepted
    rw [admits_cons,ite_eq_left accepted.1]
    cases tail with
    | nil =>
      cases last
      exact ⟨by simp,by intro u rest eq;cases eq;exact Nat.le_refl _⟩
    | cons u rest =>
      obtain ⟨admit,lower⟩ := ih seq accepted.2 last
      have := lower u rest rfl
      have := adj u rest rfl
      have := head.bounds valid hit
      have lt : w.pos < v.pos := by omega
      rw [ite_eq_right (by simpa using Nat.ne_of_lt lt)]
      exact ⟨admit,by intro z others eq; cases eq; omega⟩

def checkpoint (lib : FindNext.Library) (x : FindNext.Opening) (a : FindNext.SiteInfo)
    (img : Image) (dt : File) (limit : Nat) (calls : List Visit) : Option Visit := do
  let v ← calls.getLast?
  guard (x.accepts a img dt (scanMask dt))
  guard (calls.head?.map Visit.pos == some (x.first dt))
  guard (supports lib a img dt (ascii "chosen") limit calls)
  return v

/-- This interface covers the case with at least one completed skip.
An immediate match and an empty root require a different entry path. -/
def endpoint (lib : FindNext.Library) (x : FindNext.Opening) (a : FindNext.SiteInfo)
    (img : Image) (dt : File) (fill : Fill := .zero) : Option (Visit × Outcome) := do
  let doc ← decode dt fill
  let r := report doc "chosen"
  let v ← checkpoint lib x a img dt doc.hdr.stop r.calls
  return (v,r.outcome)

structure EndAt (lib : FindNext.Library) (x : FindNext.Opening) (a : FindNext.SiteInfo)
    (img : Image) (dt : File) (doc : Document) (fill : Fill) (v : Visit) (o : Outcome) : Prop where
  valid : Valid dt doc fill
  outcome : (report doc "chosen").outcome = o
  final : (report doc "chosen").calls.getLast? = some v
  anchor : (report doc "chosen").calls.head?.map Visit.pos = some (x.first dt)
  start : x.accepts a img dt (scanMask dt) = true
  scan : lib.scan a img dt (scanMask dt) (FindNext.Opening.limit dt) (x.first dt)
    (· == v.pos) = some (v.pos,v.stop,v.depth)
  contact : After doc (ascii "chosen") v o

theorem scan_last [Stack.Window] {lib : FindNext.Library} {name : String} (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (last : (report doc name).calls.getLast? = some v)
    (first : (report doc name).calls.head?.map Visit.pos = some (x.first dt))
    (paths : supports lib a img dt (ascii name) doc.hdr.stop (report doc name).calls = true) :
    lib.scan a img dt (scanMask dt) (FindNext.Opening.limit dt) (x.first dt)
      (· == v.pos) = some (v.pos,v.stop,v.depth) := by
  apply route_scan (name := name) valid hit
  obtain ⟨code,room⟩ := Bool.and_eq_true_iff.mp paths
  have admitted := ((sequence valid (ascii name)).admits_last valid hit room last).1
  simp only [route,first,beq_self_eq_true,code,Bool.and_self,guard,ite_true,pure,bind,Option.bind_some]
  exact admitted

theorem checkpoint_sound (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (ok : checkpoint lib x a img dt doc.hdr.stop (report doc "chosen").calls = some v) :
    EndAt lib x a img dt doc fill v (report doc "chosen").outcome := by
  obtain ⟨w,last,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,start,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,first,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,all,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp only [guard] at start first all
  split at start <;> try cases start
  split at first <;> try cases first
  split at all <;> try cases all
  rename_i initial anchor paths
  have align := beq_iff_eq.mp anchor
  exact ⟨valid,rfl,last,align,initial,scan_last valid hit last align paths,
    (observed valid (ascii "chosen")).follows _ last⟩

theorem endpoint_sound (hit : Runtime.discover dt = some rs)
    (ok : endpoint lib x a img dt fill = some (v,o)) :
    ∃ doc, EndAt lib x a img dt doc fill v o := by
  obtain ⟨doc,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,steps,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨doc,checkpoint_sound (decode_iff.mp head) hit steps⟩

end Library

end M0.Runtime.Fdt.Format
