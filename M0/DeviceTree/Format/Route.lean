import M0.DeviceTree.Format.Comparison
import M0.Certificates.Family.Queries.FindNext.Read

/-! Recover the machine's entire sibling prefix from a root query.
One template check covers all visits in the prefix.
No decoder, block count, or relocation exclusion is assumed for a child. -/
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

variable [Stack.Window]

variable {a : FindNext.SiteInfo} {lib : FindNext.Library} {x : FindNext.Opening}
  {img : Image} {rs : Resources} {select : Nat → Bool}

/-- Check precisely the calls up to and including the desired one. Later
calls may use unsupported templates or require a deeper stack. -/
def admits (supported : Visit → Bool) (select : Nat → Bool) (calls : List Visit) :
    Option Visit := do
  guard ((calls.takeWhile (fun v => !select v.pos)).all supported)
  let v ← calls.find? (fun v => select v.pos)
  guard (supported v)
  return v

omit [Stack.Window] in
theorem admits_cons {supported : Visit → Bool} :
    admits supported select (v :: vs) =
      if supported v then if select v.pos then some v else admits supported select vs else none := by
  cases h : select v.pos <;> cases ok : supported v <;>
    simp [admits,h,ok,guard,List.takeWhile,List.find?]

omit [Stack.Window] in
theorem Completed.bounds (h : Completed doc target v) (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs) :
    v.pos+4 ≤ v.stop ∧ v.stop+4 ≤ doc.hdr.stop := by
  have node := h.tree valid hit
  obtain ⟨_,props,children⟩ := node.contents
  have lo := props.bound
  have hi := children.bounds
  unfold SkipReturn.body at lo
  omega

/-- The chain is established from adjacent visits. The only length
bound is the number of words left in the checked structure block. -/
theorem Sequence.read (seq : Sequence doc target vs) (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs) (first : Starts j vs)
    (code : ready lib a img dt target = true)
    (accepted : admits (fits a doc.hdr.stop) select vs = some v)
    (room : (doc.hdr.stop-j)/4 ≤ n) :
    lib.read a img dt (scanMask dt) doc.hdr.stop select n j = some (v.pos,v.stop,v.depth) := by
  induction vs generalizing j n with
  | nil => cases accepted
  | cons w rest ih =>
    have eq := first w rest rfl
    subst j
    obtain ⟨step,adj,tail⟩ := seq
    obtain ⟨lo,hi⟩ := step.bounds valid hit
    rw [admits_cons] at accepted
    split at accepted
    · rename_i ok
      have path := step.comparison valid hit code ok
      have cap : 80*(w.depth+1)+192 ≤ a.top := (of_decide_eq_true ok).2.2
      have parsed := valid.scan_decode hit step.shape
      cases n with
      | zero => omega
      | succ n =>
        rw [FindNext.Library.read]
        simp only [path,guard,ite_true,pure,bind,Option.bind_some,parsed,ite_eq_left cap]
        split at accepted
        · rename_i chosen
          cases accepted
          rw [ite_eq_left chosen]
        rename_i later
        rw [ite_eq_right later]
        exact ih tail adj accepted (by omega)
    cases accepted

def report (doc : Document) (target : String) := direct doc.hdr (ascii target) doc.tokens

/-- The static opening must reach the first completed skip. The
selection predicate can refer to the file, a name, or a file offset. -/
def route (lib : FindNext.Library) (x : FindNext.Opening) (a : FindNext.SiteInfo)
    (img : Image) (dt : File) (doc : Document) (target : String) (select : Nat → Bool) :
    Option Visit := do
  let calls := (report doc target).calls
  guard (calls.head?.map Visit.pos == some (x.first dt) && ready lib a img dt (ascii target))
  admits (fits a doc.hdr.stop) select calls

theorem admitted_scan {name : String} {start : Nat} (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs)
    (head : (report doc name).calls.head?.map Visit.pos = some start)
    (code : ready lib a img dt (ascii name) = true)
    (accepted : admits (fits a doc.hdr.stop) select (report doc name).calls = some v) :
    lib.scan a img dt (scanMask dt) (FindNext.Opening.limit dt) start select =
      some (v.pos,v.stop,v.depth) := by
  have first : Starts start (report doc name).calls := by
    intro w tail eq
    rw [eq] at head
    exact Option.some.inj head
  have limit : FindNext.Opening.limit dt = doc.hdr.stop :=
    (Limits.of_header valid.head).structureEnd.symm
  rw [limit,FindNext.Library.scan]
  exact (sequence valid (ascii name)).read valid hit first code accepted (Nat.le_refl _)

theorem route_scan {name : String} (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs)
    (accepted : route lib x a img dt doc name select = some v) :
    lib.scan a img dt (scanMask dt) (FindNext.Opening.limit dt) (x.first dt) select =
      some (v.pos,v.stop,v.depth) := by
  unfold route at accepted
  obtain ⟨_,ok,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  unfold guard at ok
  split at ok <;> try cases ok
  rename_i validPath
  obtain ⟨head,code⟩ := Bool.and_eq_true_iff.mp validPath
  exact admitted_scan (name:=name) valid hit (beq_iff_eq.mp head) code accepted

end Library

end M0.Runtime.Fdt.Format
