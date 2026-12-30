import M0.Certificates.Family.Traversal.Fields.Proof
import M0.Certificates.Family.Queries

/-! Transfer one ancillary DTB query across structural edits. Every protected
read was excluded during source execution. The target must keep every
observed byte, the descriptor, and a compatible ordinary scan mask. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Traversal.Fields

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

section
variable [Stack.Window] {h h' : Mask} {d e : Data}
    {post : Cut → Prop} {c : Cut} {n : Nat}

/-- Retain the exact cut list and postcondition. Changing either a queried
byte or the set of target reads allowed by the guard can invalidate reuse. -/
theorem Trace.retarget (source : Trace h d post c n)
    (relax : ∀ i k, h.outside i k → h'.outside i k) (data : Compatible h d e) :
    Trace h' e post c n := by
  have advance {u t : Cut} {k : Nat} (ok : Family.advance h d u k = some t) :
      Family.advance h' e u k = some t := by
    obtain ⟨⟨p,s⟩,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    have step := reuseRun relax data (rule := Queries.Segments.bytes h d)
      ((Queries.Segments.run_eq _ k _ _ _).trans run)
    rw [Family.advance,step]
    rfl
  obtain ⟨pieces,rfl,valid⟩ := source
  refine ⟨pieces,rfl,?_⟩
  induction pieces generalizing c with
  | nil => exact ⟨advance valid.1,valid.2⟩
  | cons pair rest ih =>
    obtain ⟨k,t⟩ := pair
    exact ⟨advance valid.1,ih valid.2⟩
end

namespace Queries
variable {img : Image} {src dt : File} {kind : Search} {fields : List Hole}

def Search.trace (img : Image) (dt : File) (h : Mask) (n : Nat) : Search → Prop
  | .arguments => @Trace Stack.Window.whole h (Args.data img dt) Args.Final (Args.start dt) n
  | .reservations => @Trace Stack.Window.deep h (Discover.data img dt)
      (fun c => Reserve.empty c = true) (Reserve.start dt) n
  | .initramfs => @Trace Stack.Window.deep h (Reserve.initData img dt)
      (fun c => Reserve.noInitrd c = true) Reserve.initStart n

structure Saved (img : Image) (src : File) (kind : Search) (fields : List Hole) where
  blocks : Nat
  checked : kind.trace img src (mask src fields) blocks

/-- A hit on one query has no implications for the remaining parser calls.
In particular, changing a suffix skipped by /chosen may affect the
reserved-memory search. -/
theorem Saved.reuse (q : Saved img src kind fields) (ok : accepts src dt fields = true) :
    kind.trace img dt (scanMask dt) q.blocks := by
  have m := Match.check ok
  cases kind with
  | arguments =>
    letI : Stack.Window := .whole
    rw [Search.trace,m.agree.chosen]
    exact Trace.retarget q.checked m.weaker (m.agree.args img)
  | reservations =>
    letI : Stack.Window := .deep
    rw [Search.trace,m.agree.reserve]
    exact Trace.retarget q.checked m.weaker (m.agree.memory img)
  | initramfs =>
    letI : Stack.Window := .deep
    exact Trace.retarget q.checked m.weaker (m.agree.initrd img)

end Queries
end M0.Runtime.Reloc.Family
