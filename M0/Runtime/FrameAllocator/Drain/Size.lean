import M0.Runtime.FrameAllocator.Drain.Trace

/-! Partial sums of disjoint ordered submissions fit below the RAM
limit, regardless of how many usable regions were split. -/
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

theorem span (p : Plan b) (supply : Captured.Supply b c r) (mem : job ∈ schedule b c) :
    (value b c job).lo.toNat + (Step.bytes b c job).toNat = (value b c job).hi.toNat := by
  have nonempty := (Advance.bounded p supply mem).nonempty
  rw [Step.bytes,BitVec.toNat_sub_of_le (BitVec.le_of_lt nonempty)]
  rw [BitVec.lt_def] at nonempty
  omega

private theorem bound (p : Plan b) (supply : Captured.Supply b c r)
    (suffix : xs <:+ schedule b c) {first : Nat} (start : first ≤ b.limit.toNat)
    (below : ∀ j ∈ xs, first ≤ (value b c j).lo.toNat) :
    first + size b c xs ≤ b.limit.toNat := by
  induction xs generalizing first with
  | nil => exact start
  | cons j ys ih =>
    have member := suffix.mem List.mem_cons_self
    have before := below j List.mem_cons_self
    have exactLen := span p supply member
    have top := (Advance.bounded p supply member).upper
    have rest := ih ((List.suffix_cons j ys).trans suffix) top
      (fun _ hit => Nat.le_of_lt (Advance.gap p supply suffix hit))
    rw [show size b c (j::ys) = (Step.bytes b c j).toNat + size b c ys from by
      simp only [size,List.map_cons,List.sum_cons]]
    omega

theorem size_bound (p : Plan b) (supply : Captured.Supply b c r) (suffix : xs <:+ schedule b c) :
    b.base.toNat + size b c xs ≤ b.limit.toNat := by
  have after (j) (hit : j ∈ schedule b c) : b.base.toNat ≤ (value b c j).lo.toNat := by
    obtain ⟨inside,frame,_⟩ := Advance.begins p supply hit
    have low := ((Advance.unclaimed p supply frame).mp ⟨j,hit,inside⟩).ram.1
    rw [(FrameMeta.endpoints p.valid).1]
    exact low
  have first := Advance.firstMem p supply
  have endAt := (Advance.bounded p supply first).upper
  have lt := (Advance.bounded p supply first).nonempty
  exact bound p supply suffix (Nat.le_trans (after _ first)
    (Nat.le_trans (Nat.le_of_lt lt) endAt)) fun j mem => after j (suffix.mem mem)

theorem size_lt (p : Plan b) (supply : Captured.Supply b c r) :
    size b c (schedule b c) < 2^64 := by
  have total := size_bound p supply List.suffix_rfl
  have top := b.limit.isLt
  omega

theorem size_exact (p : Plan b) (supply : Captured.Supply b c r) :
    (BitVec.ofNat 64 (size b c (schedule b c))).toNat = size b c (schedule b c) :=
  Nat.mod_eq_of_lt (size_lt p supply)

end M0.Runtime.FrameAllocator.Drain
