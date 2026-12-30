import M0.Runtime.Kspace.Pool.Divide.Publish
import M0.Runtime.FrameAllocator.PushChunk.Effects

/-! A single descending iteration touches the left order word, the
stack result base buffer, the right descriptor, one header and optionally
the list-ID counter. The set's total and all other lists survive. -/
namespace M0.Runtime.Kspace.Pool.Divide.Round
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open Report (Word)
open Identity (assign Assigned identity successor)
open Insertion (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s u v : State} {a sp : PAddr} {req i : Nat} {model : Model}

structure Trace (b : BootConfig) (s u v : State) (a sp : PAddr) (req i : Nat) (model : Model) (base : PAddr) (cap : Nat) : Prop where
  start : Loop b s a sp req (i+1) model base cap
  le : req ≤ i
  located : Located b s u a sp i
  claimed : ClaimRight.Post b u v (right a i) i

def tagged (base : PAddr) (b : BootConfig) (v : State) (a : PAddr) (i : Nat) (model : Model) :=
  Identity.result base b v (right a i) i (model.tag i) model.source

def result (base : PAddr) (b : BootConfig) (v : State) (a : PAddr) (i : Nat) (model : Model) :=
  Attach.result base b (tagged base b v a i model) (right a i) i

def update (model : Model) (a : PAddr) (i : Nat) := Stock.insert model (right a i) i

namespace Trace
variable (h : Trace b s u v a sp req i model base cap)
include h

theorem small : i < cap := Nat.lt_of_succ_lt h.start.small
theorem empty : model.heads i = [] := h.start.skipped i h.le (Nat.lt_succ_self _)
theorem safe : model.source.toNat < 2^63-1 := by
  have room := h.start.room
  have le := h.le
  omega

theorem frame : Slot.Frame b (right a i) :=
  (h.start.interior.half h.start.bound (Nat.lt_succ_self _)).frame

theorem layout (p : Plan b) : Place b (right a i) i base cap :=
  ⟨p,h.start.table,h.small,h.frame⟩

theorem before (p : Plan b) {q len x} (w : Word s.mem q len x)
    (lo : initRoPA.toNat ≤ q.toNat) (hi : q.toNat + len ≤ Input.Tail.apPA.toNat) :
    Word v.mem q len x := by
  have low := h.start.interior.frame.afterDataAt p 2 (by decide)
  have high := h.frame.afterDataAt p 0 (by decide)
  exact h.claimed.writes.keep (h.located.writes.keep
    (other w (.inr (Nat.le_trans hi low)) _) (.inl (Nat.le_trans h.start.layout.above lo)))
    (.inr (Nat.le_trans hi high))

theorem header (p : Plan b) : Identity.Header base v.mem i (model.tag i) := by
  have bucket := h.start.stored.bucket i h.small
  rw [h.empty] at bucket
  have keep {off y} (ok : off ∈ [0,8,16,24]) (w : Word s.mem (field base i off) 8 y) :
      Word v.mem (field base i off) 8 y := by
    have bd := h.start.table.bounds h.small off ok
    rw [h.start.table.last] at bd
    have upper := h.start.table.below
    unfold Insertion.bytes at upper
    exact h.before p w (Nat.le_trans h.start.table.above bd.1) (by omega)
  exact ⟨keep (by decide) bucket.head,keep (by decide) bucket.tail,
    keep (by decide) bucket.length,keep (by decide) bucket.label⟩

theorem counter (p : Plan b) : Word v.mem ListId.counter 8 model.source :=
  h.before p h.start.stored.source (by decide +kernel) (by decide +kernel)

theorem assigned (p : Plan b) : Assigned base b v.mem (right a i) i (model.tag i) model.source :=
  Identity.assigned (h.layout p) (h.header p) h.claimed.owned (h.counter p)

theorem ready (p : Plan b) :
    Identity.Ready b v (right a i) i (model.tag i) model.source base cap := by
  have keep (j : BitVec 5) (n : j ∉ [1,10,11,12,13,27]) (n11 : j ≠ 11) (n13 : j ≠ 13) :=
    (h.claimed.keeps j n11 n13).trans (h.located.keeps j n)
  refine ⟨(keep 22 (by decide) (by decide) (by decide)).trans (h.start.list.trans
      (stepVA base h.start.bound)),(h.claimed.keeps 10 (by decide) (by decide)).trans h.located.cursor,
    (keep 26 (by decide) (by decide) (by decide)).trans h.start.counter,
    (keep 8 (by decide) (by decide) (by decide)).trans h.start.limit,
    (h.header p).head,(h.header p).label,h.claimed.owned.tag,h.counter p,h.start.table,h.small,h.safe⟩

theorem attach (p : Plan b) :
    Attach.Ready b (tagged base b v a i model) (right a i) req i base cap :=
  Identity.attach (h.layout p) (h.ready p) (h.assigned p)
    ((h.claimed.keeps 18 (by decide) (by decide)).trans ((h.located.keeps 18 (by decide)).trans h.start.current))
    ((h.claimed.keeps 9 (by decide) (by decide)).trans ((h.located.keeps 9 (by decide)).trans h.start.requested)) h.le

theorem bucket (p : Plan b) : Insertion.Bucket b (result base b v a i model).mem base i
    (identity (model.tag i) model.source) [right a i] :=
  Publish.bucket (h.layout p) h.frame (h.start.interior.half h.start.bound (Nat.lt_succ_self _)).aligned
    (h.assigned p).header (h.assigned p).owned

theorem count (p : Plan b) :
    Word (result base b v a i model).mem ListId.counter 8 (update model a i).source :=
  Publish.countWord (id := identity (model.tag i) model.source) (h.layout p) (h.assigned p).count

end Trace
end M0.Runtime.Kspace.Pool.Divide.Round
