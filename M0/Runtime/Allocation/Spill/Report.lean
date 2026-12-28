import M0.Runtime.Allocation.Spill.Log
import M0.Runtime.Metadata.Retain

/-! The frame metadata scan preserves the two allocator cursors and
every copied word. When the high pool adjoins the low one, the pointer
table and the three per-CPU fields still satisfy the ordinary AP report. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL M0.Early M0.Regions.Normalize M0.Runtime.Report

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

/-- The low cursor stops at the split. Only the high cursor advances
past the first high page. -/
abbrev Cursors (b : BootConfig) (m : Memory) :=
  Fields (boot b).arena m 0x100000000 0 (BitVec.ofNat 64 (metaStart b))

/-- Both cursors are inside the source page, so each snapshot records
the two values observed by that iteration of memcpy. -/
def Pages (b : BootConfig) (input output : Memory) : Prop :=
  ∃ start, Writes input start framePA 80 ∧
    ∀ i < b.harts-1, Published (boot b) start output i

structure Result (b : BootConfig) (m : Memory) (t : State) : Prop where
  endState : Metadata.End b t
  published : Report.Published b t.mem
  allocator : Cursors b t.mem
  copies : Report.Copies b t.mem
  pages : Pages b m t.mem

variable {b : BootConfig} {m u : Memory} {s : State} {l : Layout b}

/-- Transport a complete page and its pointer for either pool. -/
theorem Published.retained {i : Nat} {initial : Memory} (v : l.Valid)
    (h : Published l initial m i) (hi : i < b.harts-1) (pres : Metadata.Retains m u) :
    Published l initial u i := by
  have page := v.page hi
  have safe {a : PAddr} {n : Nat} (lo : (table b).toNat ≤ a.toNat) :
      Metadata.untouched a n := Metadata.afterTable (b := b) (v.plan.base ▸ lo)
  exact h.keep page (pres h.cell (safe (v.plan.slotLow (Nat.le_of_lt hi))))
    fun lo _ word => pres word (safe (Nat.le_trans page.low lo))

theorem Pages.report (v : (boot b).Valid) (h : AtMeta (boot b) m s)
    (cross : 2^32 < metaStart b)
    (first : Pools.lastBytes (layoutFor b) ≤ Pools.middleBytes (layoutFor b))
    (pres : Metadata.Retains s.mem u) (pages : Pages b m u) : Report.Copies b u := by
  obtain ⟨_,_,done⟩ := pages
  unfold Report.Copies
  rw [ite_eq_left v.multi,ite_eq_left v.multi]
  refine ⟨pres h.base (by decide +kernel),pres h.length (by decide +kernel),
    pres h.flag (by decide +kernel),fun i => ?_⟩
  obtain ⟨ptr,data,_⟩ := done i i.isLt
  rw [bootTarget v.plan cross first] at ptr data
  exact ⟨ptr,data⟩

private theorem cursors (v : (boot b).Valid) (h : AtMeta (boot b) m s)
    (cross : 2^32 < metaStart b)
    (first : Pools.lastBytes (layoutFor b) ≤ Pools.middleBytes (layoutFor b))
    (space : Space b u) (pres : Metadata.Retains s.mem u) : Cursors b u := by
  have fields := h.fields
  obtain ⟨low,high⟩ := finalCursors v.plan cross first
  rw [low,high] at fields
  have lock := pres fields.flag (by decide +kernel)
  refine ⟨hasInside space.low (by unfold View.Interval.inside; decide +kernel),
    wholeWord space.sep ⟨_,lock⟩,lock,pres fields.active ?_,pres fields.base ?_,
    pres fields.limit ?_,pres fields.second ?_,pres fields.high ?_,
    pres fields.cursor ?_,pres fields.last ?_⟩
  all_goals decide +kernel

theorem AtMeta.logReport (v : (boot b).Valid) (h : AtMeta (boot b) m s)
    (space : Space b m) (fixed : Fixed b m) (rs : Report.Regions b m)
    (cross : 2^32 < metaStart b)
    (first : Pools.lastBytes (layoutFor b) ≤ Pools.middleBytes (layoutFor b)) :
    ∃ t, program.run b.ram KA.frameMeta s 57 = some (KA.fmtWrite,t) ∧
      Result b m t ∧ Metadata.Retains s.mem t.mem := by
  obtain ⟨t,run,e,pres⟩ := h.logEntry v space fixed rs
  have pages : Pages b m t.mem := by
    obtain ⟨start,w,done⟩ := h.copies
    exact ⟨start,w,fun i hi => (done i hi).retained v hi pres⟩
  have after := space.transport ((runShape run).trans h.shape)
  have f := h.frame.fixed fixed
  refine ⟨t,run,⟨e,⟨pres h.id ?_,pres h.count ?_,pres f.base ?_,pres f.len ?_,pres f.tree ?_,
    e.early,pres f.isa ?_,pres f.log ?_,e.serial⟩,cursors v h cross first after pres,
    pages.report v h cross first pres,pages⟩,pres⟩
  all_goals decide +kernel

end M0.Runtime.Allocation.Spill
