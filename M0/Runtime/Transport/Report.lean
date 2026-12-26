import M0.Runtime.Transport.Program
import M0.Runtime.TailResult
import Batteries.Tactic.OpenPrivate

/-! A successful observation only borrows existing bytes. Consequently the
entire report, including all AP slots, is preserved by simulation. -/
namespace M0.Runtime.Simulation
open MachCSL LeanRV64D M0.Early Report
open private M0.Runtime.Report.unchanged from M0.Runtime.TailResult

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (R : Simulation)

theorem word {m t : Memory} {a : PAddr} {n : Nat} {v : BitVec (8*n)}
    (r : R.rel m t) (h : Word m a n v) : Word t a n v := by
  obtain ⟨u, eq, _⟩ := R.access r (show Early.access a n none m = some (v,m) from h)
  rw [M0.Runtime.Report.unchanged eq] at eq
  exact eq

theorem stack {m t : Memory} {b : BootConfig}
    (r : R.rel m t) (h : Stack b m) : Stack b t := by
  have lift {a : PAddr} {n : Nat} {v : BitVec (8*n)} :
      Word m a n v → Word t a n v := R.word r
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17⟩ := h
  exact ⟨lift p1, lift p2, lift p3, lift p4,
    lift p5, lift p6, lift p7, lift p8,
    lift p9, lift p10, lift p11, lift p12,
    lift p13, lift p14, lift p15, lift p16,
    lift p17⟩

theorem regions {m t : Memory} {b : BootConfig}
    (r : R.rel m t) (h : Report.Regions b m) : Report.Regions b t := by
  refine ⟨R.word r h.1,?_⟩
  intro i
  obtain ⟨a,c,d⟩ := h.2 i
  exact ⟨R.word r a, R.word r c, R.word r d⟩

theorem report {s t : State} {b : BootConfig}
    (r : R.holds s t) (h : Report b s) : Report b t := by
  have lift {a : PAddr} {n : Nat} {v : BitVec (8*n)} :
      Word s.mem a n v → Word t.mem a n v := R.word r.2
  refine ⟨h.count,h.capacity,h.layout,?_,?_,?_,?_,?_,?_⟩
  · rw [← r.1]
    exact h.arguments
  · exact R.stack r.2 h.stack
  · unfold Published
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := h.published
    exact ⟨lift p1, lift p2, lift p3, lift p4,
      lift p5, lift p6, lift p7, lift p8,
      lift p9⟩
  · exact R.regions r.2 h.regions
  · unfold Allocator
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := h.allocator
    exact ⟨lift p1, lift p2, lift p3, lift p4,
      lift p5, lift p6, lift p7, lift p8⟩
  · obtain ⟨base, count, ready, copies⟩ := h.copies
    refine ⟨lift base, lift count, lift ready, ?_⟩
    intro i
    obtain ⟨p1,p2,p3,p4⟩ := copies i
    exact ⟨lift p1, lift p2, lift p3, lift p4⟩

end M0.Runtime.Simulation
