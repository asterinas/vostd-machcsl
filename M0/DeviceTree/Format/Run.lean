import M0.DeviceTree.Format.Route
import M0.DeviceTree.Format.Link

/-! From one checked DTB and reusable code evidence to the actual
linked program. The proof finishes at the return from the selected
skip. Caller behavior after this point remains a separate contract. -/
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

local instance queryWindow : Stack.Window := .whole

variable {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources} {select : Nat → Bool}

structure Site (a : FindNext.SiteInfo) (img : Image) : Prop where
  aligned : a.top%8 = 0
  cursor : a.point%8 = 0
  below : a.top+80 ≤ a.point
  fits : a.point+16 ≤ 0xce70
  ro : ∀ d, SkipReturn.MaskLiteral (Reloc.Args.data img d)

theorem Site.fitsFile (site : Site a img) (valid : Valid dt doc fill) :
    FindNext.Fits a img dt (FindNext.Opening.limit dt) := by
  have bound := Limits.of_header valid.head
  have size : dt.size < 2^32 := by
    rw [←valid.constructor_checks.2]
    exact BitVec.isLt _
  have lim : FindNext.Opening.limit dt = doc.hdr.stop := bound.structureEnd.symm
  have := bound.inside
  exact ⟨by omega,by omega,by omega,site.aligned,site.cursor,site.below,site.fits,site.ro dt⟩

theorem admits_member {supports : Visit → Bool}
    (ok : admits supports select vs = some v) : v ∈ vs := by
  induction vs with
  | nil => cases ok
  | cons w vs ih =>
    rw [admits_cons] at ok
    split at ok
    · split at ok
      · cases ok
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih ok)
    cases ok

theorem Sequence.member (h : Sequence doc target vs) (mem : v ∈ vs) :
    Completed doc target v := by
  induction vs with
  | nil => cases mem
  | cons w vs ih =>
    obtain ⟨head,_,tail⟩ := h
    rcases List.mem_cons.mp mem with rfl|old
    · exact head
    exact ih tail old

theorem route_member {name : String} (valid : Valid dt doc fill)
    (ok : route lib x a img dt doc name select = some v) :
    v ∈ (report doc name).calls ∧ Completed doc (ascii name) v := by
  unfold route at ok
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp ok
  have mem := admits_member accepted
  exact ⟨mem,(sequence valid (ascii name)).member mem⟩

/-- The first argument is an already checked comparison library.
The result identifies a completed call before a hit, miss or diagnostic. -/
def chosen (lib : FindNext.Library) (x : FindNext.Opening) (a : FindNext.SiteInfo)
    (img : Image) (dt : File) (select : Nat → Bool) (fill : Fill := .zero) : Option Visit := do
  let doc ← decode dt fill
  guard (x.accepts a img dt (scanMask dt))
  route lib x a img dt doc "chosen" select

/-- Static evidence is independent of the DTB. The only dynamic check
beyond the runtime preconditions is `chosen`. It checks the structural
profile, the root comparisons and the stack cost of the selected prefix. -/
theorem chosen_run [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (site : Site a img) (key : a.key = FindNext.chosen) (checked : x.checked = true)
    (accepted : chosen lib x a img dt select fill = some v)
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39) :
    select v.pos = true ∧
    (∃ doc, Valid dt doc fill ∧ v ∈ (report doc "chosen").calls ∧
      Completed doc (ascii "chosen") v) ∧
    SkipEnter.Function.Agrees dt (FindNext.Opening.limit dt) (x.first dt) v.stop ∧
    SkipEnter.Function.Agrees dt (FindNext.Opening.limit dt) v.pos v.stop ∧
    ∃ n q, FindNext.At a img dt (FindNext.Opening.limit dt) v.pos (x.blocks+n) q ∧
      FindNext.Searching q.model.cells a.stack FindNext.chosen ∧
      SkipEnter.Function.Reached i img q.model (x.blocks+n) a.stack a.cursor FindTail.miss
        (FindNext.Opening.limit dt) v.stop := by
  obtain ⟨doc,h,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  have valid := decode_iff.mp h
  obtain ⟨_,start,admitted⟩ := Option.bind_eq_some_iff.mp accepted
  unfold guard at start
  split at start
  · rename_i init
    have scan := route_scan valid i.decoded admitted
    obtain ⟨selected,walk,step,n,q,entry,done⟩ := FindNext.Library.query checked init scan
      (site.fitsFile valid) i geom ok mapped
    have state := entry.input.pending.toSearching
    rw [key] at state
    exact ⟨selected,⟨doc,valid,route_member valid admitted⟩,walk,step,n,q,entry,state,done⟩
  cases start

end Library

end M0.Runtime.Fdt.Format
