import M0.Runtime.FrameAllocator.Drain.Size
import M0.Runtime.FrameAllocator.Lists.Position

/-! Flatten the submissions into a single sequence of disjoint
aligned blocks. A tracked page belongs to a block of a live free
list exactly when no earlier allocator or reserved region claimed it. -/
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

def portion (b : BootConfig) (c : Cursors) (job : Job) : List Block :=
  Lists.blocks (value b c job).lo (Step.bytes b c job)

def blocks (b : BootConfig) (c : Cursors) (xs : List Job) :=
  xs.flatMap (portion b c)

theorem finish_eq (b : BootConfig) (c : Cursors) (xs : List Job) (model : Model) :
    finish b c xs model = model.submit (blocks b c xs) := by
  induction xs generalizing model with
  | nil => rfl
  | cons j ys ih =>
    change finish b c ys (Step.result b c j model) = _
    rw [ih,show blocks b c (j::ys) = portion b c j ++ blocks b c ys from rfl,Model.submit_append]
    rfl

theorem member {k : Nat} :
    a ∈ (finish b c xs .initial).heads k ↔ (⟨a,k⟩ : Block) ∈ blocks b c xs := by
  rw [finish_eq,Model.mem_iff]
  simp only [Model.initial,List.not_mem_nil,or_false]

variable (p : Plan b) (supply : Captured.Supply b c r) (cov : Descriptor.covered b)
include p supply cov

theorem partition (mem : job ∈ schedule b c) :
    Lists.Covers (portion b c job) (value b c job).lo.toNat (value b c job).hi.toNat := by
  rw [← span p supply mem]
  exact Lists.covers (Advance.range p supply cov mem)

theorem sorted (suffix : xs <:+ schedule b c) :
    (blocks b c xs).Pairwise (fun x y => x.stop ≤ y.addr.toNat) := by
  induction xs with
  | nil => exact .nil
  | cons j ys ih =>
    have fst := partition p supply cov (suffix.mem List.mem_cons_self)
    have rest := (List.suffix_cons j ys).trans suffix
    rw [blocks,List.flatMap_cons,List.pairwise_append]
    refine ⟨fst.sorted,ih rest,?_⟩
    intro u first v later
    obtain ⟨i,hit,inside⟩ := List.mem_flatMap.mp later
    have lo := ((partition p supply cov (rest.mem hit)).member inside).1
    have gap := Advance.gap p supply suffix hit
    exact Nat.le_trans (fst.member first).2.1 (Nat.le_trans (Nat.le_of_lt gap) lo)

theorem distinct :
    ((blocks b c (schedule b c)).map Block.addr).Nodup :=
  Lists.distinctOfSorted (sorted p supply cov List.suffix_rfl)

theorem unique {pos : Nat} (first : x ∈ blocks b c (schedule b c))
    (second : y ∈ blocks b c (schedule b c)) (left : x.contains pos) (right : y.contains pos) :
    x = y :=
  Lists.uniqueOfSorted (sorted p supply cov List.suffix_rfl) first second left right

theorem total (suffix : xs <:+ schedule b c) :
    ((blocks b c xs).map (fun x => Buddy.chunkBytes x.order)).sum = size b c xs := by
  induction xs with
  | nil => rfl
  | cons j ys ih =>
    have mem := suffix.mem List.mem_cons_self
    have len := span p supply mem
    have count := (partition p supply cov mem).span
    have eq := Nat.add_left_cancel (count.trans len.symm)
    have tail := ih ((List.suffix_cons j ys).trans suffix)
    rw [show blocks b c (j::ys) = portion b c j ++ blocks b c ys from rfl,List.map_append,List.sum_append,eq]
    rw [show size b c (j::ys) = (Step.bytes b c j).toNat + size b c ys from by
      simp only [size,List.map_cons,List.sum_cons]]
    exact congrArg (_ + ·) tail

theorem coverage (frame : Slot.Frame b a) :
    Mark.Unclaimed b c a ↔ ∃ x ∈ blocks b c (schedule b c), x.contains a.toNat := by
  rw [← Advance.unclaimed p supply frame]
  constructor
  · rintro ⟨j,mem,inside⟩
    obtain ⟨x,part,hit⟩ := ((partition p supply cov mem).lookup (pos := a.toNat)).mp inside
    exact ⟨x,List.mem_flatMap.mpr ⟨j,mem,part⟩,hit⟩
  rintro ⟨x,mem,hit⟩
  obtain ⟨j,present,part⟩ := List.mem_flatMap.mp mem
  exact ⟨j,present,(partition p supply cov present).lookup.mpr ⟨x,part,hit⟩⟩

theorem allocated (frame : Slot.Frame b a) :
    Mark.Unclaimed b c a ↔ ∃ x : Block,
      x.addr ∈ (finish b c (schedule b c) .initial).heads x.order ∧ x.contains a.toNat := by
  rw [coverage p supply cov frame]
  simp only [member]

end M0.Runtime.FrameAllocator.Drain
