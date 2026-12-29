import M0.Runtime.FrameAllocator.Drain.Descriptors

/-! A complete description of tracked descriptor contents. Reserved
frames retain their owners. Unclaimed frames are either a linked
block head or an interior frame whose descriptor is still unused. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize
open Schedule (Job)
open Advance (value schedule)
open Lists (Model Block)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {c : Cursors} {r : FreeRAM}
    {xs : List Job} {job : Job} {x y : Block} {a : PAddr}


structure Final (b : BootConfig) (c : Cursors) (m : Memory) : Prop where
  owned : ∀ ⦃a⦄, Slot.Frame b a → ∀ kind : SegmentKind,
    Fill.OwnedAt b m a kind.vtable ↔ Mark.role b c a = some kind
  unused : ∀ ⦃a⦄, Slot.Frame b a →
    (Slot.Cell b m a ↔ Mark.Unclaimed b c a ∧ notHead b c a)
  node : ∀ ⦃x : Block⦄ ⦃left right⦄, blocks b c (schedule b c) = left ++ x::right →
    Lists.Node b m x.order ((Model.initial.submit left).pending x.order) x.addr
      (Lists.back (Lists.starts x.order right).reverse)
      (Lists.front ((Model.initial.submit left).heads x.order))

variable {m : Memory} {img : Image} {root : RegMap} {s t : State}

theorem legalOrder (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b)
    (hit : x ∈ blocks b c (schedule b c)) : x.order < 32 := by
  obtain ⟨j,mem,inside⟩ := List.mem_flatMap.mp hit
  exact ((partition p supply cov mem).member inside).2.2.1

theorem clear_notHead (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (stored : Lists.Stored b m (finish b c (schedule b c) .initial))
    (clear : Report.Word m (Slot.pa b a 7) 8 0) : notHead b c a := by
  intro k hit
  have small : k < 32 := legalOrder p supply cov hit
  have inside := member.mpr hit
  have eq := (stored.descriptor small inside).symm.trans clear
  exact stored.tag small inside (congrArg Prod.fst (Option.some.inj eq))

theorem finalState (p : Plan b) (supply : Captured.Supply b c r)
    (cov : Descriptor.covered b) (h : Complete b img c root s t)
    (state : Mark.Classified b c s.mem) : Final b c t.mem := by
  have lists := (totals p supply h).1
  have remains {a} (frame : Slot.Frame b a) (unlisted : notHead b c a) :
      Mark.records b t.mem a (Mark.role b c a) := by
    have copy : Lists.Copy b s.mem t.mem a := unchanged p supply h state frame unlisted
    have old := state.state frame
    cases eq : Mark.role b c a <;> rw [eq] at old
    · exact copy.cell old
    exact copy.owned old
  constructor
  · intro a frame kind
    refine ⟨?_,preserved p supply cov h state frame⟩
    intro owner
    have absent := clear_notHead p supply cov lists
      (owner.side 7 (by decide) (by decide) (by decide))
    exact M0.Runtime.Metadata.Mark.unique (k := some kind) (remains frame absent) owner
  · intro a frame
    constructor
    · intro unused
      have absent := clear_notHead p supply cov lists
        (unused.side 7 (by decide) (by decide) (by decide))
      exact ⟨(state.usable frame).mp (M0.Runtime.Metadata.Mark.unique (k := none) (remains frame absent) unused),absent⟩
    rintro ⟨free,absent⟩
    have old := remains frame absent
    rw [(state.usable frame).mpr free] at old
    exact old
  intro x left right eq
  have hit : x ∈ blocks b c (schedule b c) := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
  rw [finish_eq,eq] at lists
  exact lists.placed (legalOrder p supply cov hit)

end M0.Runtime.FrameAllocator.Drain
