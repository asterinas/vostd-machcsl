import M0.DeviceTree.CPU.IteratorSource

/-! Preserve the caller's frame and boot metadata across the search.
The descriptor is read-only. The saved DTB pointer lies between the two
writable stack ranges. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Discover
open Geometry M0.Regions M0.Rust.PostFdt Allocation View Report
open private M0.Runtime.Geometry.Parser.frame from M0.Runtime.Geometry.Parser
open private M0.Runtime.Geometry.Parser.preserve from M0.Runtime.Geometry.ParserInput
local instance : Stack.Window := Stack.Window.deep

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    {st u : Bytes} {m t : Memory} {b : BootConfig} {a : PAddr} {n : Nat}

def Far (a : PAddr) (n : Nat) : Prop :=
  apart Stack.base Stack.size a n ∧ a.toNat + n ≤ Input.Tail.apPA.toNat ∧
    apart initRoPA initRoSize a n ∧ apart globalPA 56 a n

instance (a : PAddr) (n : Nat) : Decidable (Far a n) := by unfold Far; infer_instance

theorem outsideTail (hi : Input.Tail.apPA.toNat ≤ pa.toNat) (h : Far a n) :
    View.outside (bytes st (tail img pa dt)) a n := by
  intro d hd
  simp only [bytes,tail,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact h.1
  · exact Or.inr (Nat.le_trans h.2.1 hi)
  · exact h.2.2.1
  exact h.2.2.2

def Safe (a : PAddr) (n : Nat) := Far a n ∧ apart oncePA 4 a n
instance (a : PAddr) (n : Nat) : Decidable (Safe a n) := by unfold Safe; infer_instance

theorem context (c : Parser.Context b m)
    (has : View.hasSpan m (span st)) (allow : Allows (data img dt) st u)
    (old : View.simulation.rel (bytes st (tail img pa dt)) m)
    (rel : View.simulation.rel (bytes u (tail img pa dt)) t)
    (keep : ∀ {a n v}, Word m a n v → Safe a n → Word t a n v)
    (shape : t.map area = m.map area) : Parser.Context b t := by
  have links : Return.Links t := ⟨keep c.frame.links.ra (by decide +kernel),
    keep c.frame.links.info (by decide +kernel),keep c.frame.links.flag (by decide +kernel),
    keep c.frame.links.tail (by decide +kernel)⟩
  have f := M0.Runtime.Geometry.Parser.frame (stable := Safe) c.frame shape keep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) links
  refine ⟨f,rel.2.1,View.simulation.word rel (unchanged allow c.sep has c.addr (by decide +kernel)),
    ?_,keep c.offset (by decide +kernel)⟩
  let desc : Span := ⟨globalPA,56,Find.raw pa dt⟩
  have present (x : Bytes) : View.hasSpan (bytes x (tail img pa dt)) desc :=
    ⟨desc,List.mem_of_getElem? (i := 3) rfl,Subspan.refl _⟩
  have hit : desc.covers CollectEnd.header 4 = true := by
    change (Span.mk globalPA 56 (fun _ => 0)).covers CollectEnd.header 4 = true
    decide +kernel
  rw [View.field rel.2.1 (liftSpan rel (present u)) hit]
  exact (View.field c.sep (liftSpan old (present st)) hit).mp c.len

theorem decoded {s v : State} (c : Parser.Context b s.mem) (d : DecodeRoute.Done b s.mem v) :
    Parser.Context b v.mem :=
  M0.Runtime.Geometry.Parser.preserve c d.shape (fun w safe => d.keep w safe.1)

end Discover

end M0.Runtime.Reloc
