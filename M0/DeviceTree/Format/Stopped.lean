import M0.DeviceTree.Format.Endpoint
import M0.DeviceTree.Format.Saved

/-! A stopped lookup after at least one successful skip. The selected
DTB determines both endpoints of the NOP run and the call count.
The argument parser reaches its missing-node branch for every such file
whose comparison observations are supported by the library. -/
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

local instance stoppedWindow : Stack.Window := .whole

variable {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources} {select : Nat → Bool}

variable {o : Outcome} {g : Gap}

theorem EndAt.missed (h : EndAt lib x a img dt doc fill v (.stopped g))
    (saved : Saved x a img) (hit : Runtime.discover dt = some rs) :
    ∃ n t q u, FindNext.Missed a img dt (FindNext.Opening.limit dt)
      (v.stop+4) g.after n t q u := by
  obtain ⟨first,tail,room⟩ := h.contact.stopped h.valid hit
  have limit : FindNext.Opening.limit dt = doc.hdr.stop :=
    (Limits.of_header h.valid.head).structureEnd.symm
  exact FindNext.Library.missing saved.checked h.start h.scan (saved.site.fitsFile h.valid)
    (saved.boundary h.start) (saved.write dt) first tail (by rwa [limit])

theorem stopped (saved : Saved x a img) (hit : Runtime.discover dt = some rs)
    (ok : endpoint lib x a img dt fill = some (v,.stopped g)) :
    query dt "chosen" fill = some (.stopped g) ∧
    ∃ n t q u, FindNext.Missed a img dt (FindNext.Opening.limit dt)
      (v.stop+4) g.after n t q u := by
  obtain ⟨doc,endAt⟩ := endpoint_sound hit ok
  refine ⟨?_,endAt.missed saved hit⟩
  rw [query,decode_iff.mpr endAt.valid,Option.map_some]
  exact congrArg some endAt.outcome

theorem no_arguments (saved : Saved x a img) (hit : Runtime.discover dt = some rs)
    (ok : endpoint lib x a img dt fill = some (v,.stopped g)) (blocks : Nat) :
    ¬ Reloc.Args.Verified img dt blocks := by
  obtain ⟨_,_,_,_,miss⟩ := (stopped saved hit ok).2
  exact miss.rejects blocks

theorem missing_branch [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (saved : Saved x a img)
    (accepted : endpoint lib x a img dt fill = some (v,.stopped g))
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39) :
    ∃ n t, program.run i.config.ram KA.nodeFind (i.commonStart img) n =
      some (FindNext.failure,t) ∧ t.regs.get 10 = 0 := by
  obtain ⟨_,_,_,_,miss⟩ := (stopped saved i.decoded accepted).2
  exact ⟨_,miss.branch i geom ok mapped⟩

end Library

end M0.Runtime.Fdt.Format
