import M0.Runtime.Kspace.Table.Cached.Batch
import M0.Runtime.Kspace.Pool.LocalTake.Boot

/-! Free lists partition physical addresses, while the boot contract
grants ownership only above the firmware interval. Removing any batch
and then consuming its pages leaves the rest of that ownership intact.
The argument does not depend on which pool supplied the batch. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {r : FreeRAM} {root a z old : PAddr} {y y' : View}
    {history : Refill.History} {k : Nat} {xs : List PAddr}

/-- Physical ownership of free-list pages in the kernel handoff. -/
def Available (b : BootConfig) (r : FreeRAM) (y : View) : Prop :=
  ∀ {z}, Slot.Frame b z → Reserve.Covered y z → b.ram.contains z 4096 ∧
    (Bare.entryPC.toNat ≤ z.toNat → available r.free z 4096)

namespace Available

theorem initial (p : Plan b) (fund : Captured.Supply b (Mapping.remaining b) r)
    (cov : Descriptor.covered b) (ledger : Refill.Ledger b y history) :
    Available b r y := by
  intro z frame covered
  have cand := Clear.ofCoverage p fund cov frame ((ledger.remaining _).mp covered).1
  exact ⟨cand.ram,cand.owned p fund⟩

theorem take (h : Available b r y) (frame : Slot.Frame b a) (away : Reserve.Away y a) :
    Available b (r.takeRange a 4096) y := by
  intro z child hit
  obtain ⟨ram,free⟩ := h child hit
  refine ⟨ram,fun lo => (free lo).after_range ?_⟩
  have ne : a.toNat ≠ z.toNat := fun eq => away ((BitVec.eq_of_toNat_eq eq).symm ▸ hit)
  have al := frame.aligned
  have cl := child.aligned
  unfold apart
  omega

theorem retire (h : Available b r y)
    (absent : ∀ z ∈ xs, Slot.Frame b z ∧ Reserve.Away y z) :
    Available b (remainder r xs) y := by
  induction xs generalizing r with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨frame,away⟩ := absent a (by simp)
    exact ih (h.take frame away) fun z mem => absent z (List.mem_cons_of_mem _ mem)

theorem first (p : Plan b) (fund : Captured.Supply b (Mapping.remaining b) r)
    (cov : Descriptor.covered b) (ledger : Refill.Ledger b y)
    (frame : Pool.Split.Block b (Refill.block b) 3) (hit : Refill.granted b) :
    Available b (finish (Cached.initial r (Refill.block b) old)).pool y := by
  apply retire (xs := Refill.block b :: pending (Refill.block b)) (initial p fund cov ledger)
  intro z mem
  obtain ⟨child,inside⟩ := batchPage frame mem
  exact ⟨child,fun found => ((ledger.remaining _).mp found).2 ⟨hit,inside⟩⟩

theorem after (h : Available b r y) (prior : Refill.Ledger b y history)
    (later : Refill.Ledger b y' (history.take a 3)) (frame : Pool.Split.Block b a 3) :
    Available b (remainder r (a :: pending a)) y' := by
  have little : Available b r y' := by
    intro z child found
    obtain ⟨was,no⟩ := (later.remaining _).mp found
    exact h child ((prior.remaining _).mpr ⟨was,fun used => no (.inl used)⟩)
  apply little.retire
  intro z mem
  obtain ⟨child,inside⟩ := batchPage frame mem
  exact ⟨child,fun found => ((later.remaining _).mp found).2 (.inr inside)⟩

theorem fresh (h : Available b r y) (frame : Pool.Split.Block b a 3)
    (parent : Reserve.Away y root) (lo : Bare.entryPC.toNat ≤ a.toNat)
    (hi : a.toNat + 4096 ≤ linearLimit)
    (source : ∀ {pos}, (Lists.Block.mk a 3).contains pos →
      Pool.Success.Covered y.g pos ∨ Pool.Success.Covered y.l pos)
    (z : PAddr) (mem : z ∈ a :: pending a) : Fresh b root r z := by
  obtain ⟨child,inside⟩ := batchPage frame mem
  have found : Reserve.Covered y z := source inside
  obtain ⟨ram,free⟩ := h child found
  exact ⟨fun eq => parent (eq ▸ found),batchRegion frame child inside ram hi,
    free (Nat.le_trans lo inside.1)⟩

theorem localBatch (h : Available b r y) (frame : Pool.Split.Block b a 3)
    (parent : Reserve.Away y root) (lo : Bare.entryPC.toNat ≤ a.toNat)
    (hi : a.toNat + 4096 ≤ linearLimit)
    (change : Pool.LocalTake.Change y.g y.l 3 k a) :
    ∀ z ∈ a :: pending a, Fresh b root r z :=
  h.fresh frame parent lo hi (fun hit => .inr (change.coverage.inside hit))

end Available

end M0.Runtime.Kspace.Table.Cached
