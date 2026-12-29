import M0.Runtime.FrameAllocator.Lists.Coverage

/-! Every byte in a submitted interval belongs to exactly one
aligned block. The partition has the same total length as the
interval and carries no duplicate heads. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL
open Buddy (order chunkBytes)
open Chunk (following rest progress)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {xs : List Block} {lo bytes : PAddr} {first last pos : Nat}

theorem covers (range : Buddy.Range lo bytes) :
    Covers (blocks lo bytes) lo.toNat (lo.toNat + bytes.toNat) := by
  suffices ∀ fuel, bytes.toNat < fuel →
      Covers (blocks lo bytes) lo.toNat (lo.toNat+bytes.toNat) from
    this (bytes.toNat+1) (Nat.lt_succ_self _)
  intro fuel
  induction fuel generalizing lo bytes with
  | zero => omega
  | succ fuel ih =>
    intro enough
    have step := progress range
    rw [blocks_cons range]
    refine ⟨rfl,range.capacity,range.alignedChunk,?_⟩
    change Covers _ (lo.toNat + chunkBytes (order lo bytes)) _
    rw [← step.step,← step.exactEnd]
    by_cases done : rest lo bytes = 0
    · rw [done,blocks_zero]
      rfl
    have decrease := step.decrease
    exact ih (step.more done) (by omega)

theorem Block.lt (x : Block) : x.addr.toNat < x.stop :=
  Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))

theorem distinctOfSorted (h : xs.Pairwise (fun x y => x.stop ≤ y.addr.toNat)) : (xs.map Block.addr).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (List.pairwise_cons.mp h).2⟩
    intro dup
    obtain ⟨other,hit,same⟩ := List.mem_map.mp dup
    have lt := x.lt
    have bound := (List.pairwise_cons.mp h).1 _ hit
    rw [same] at bound
    omega

theorem uniqueOfSorted (h : xs.Pairwise (fun x y => x.stop ≤ y.addr.toNat)) {x y : Block} (hx : x ∈ xs) (hy : y ∈ xs)
    (left : x.contains pos) (right : y.contains pos) : x = y := by
  unfold Block.contains at left right
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|xmem <;> rcases List.mem_cons.mp hy with rfl|ymem
    · rfl
    · have bound := (List.pairwise_cons.mp h).1 _ ymem
      omega
    · have bound := (List.pairwise_cons.mp h).1 _ xmem
      omega
    exact ih (List.pairwise_cons.mp h).2 xmem ymem

namespace Covers
variable (h : Covers xs first last)
include h

theorem span : first + (xs.map (fun x => chunkBytes x.order)).sum = last := by
  induction xs generalizing first with
  | nil => exact h
  | cons x xs ih =>
    rw [← h.1,List.map_cons,List.sum_cons,← Nat.add_assoc]
    exact ih h.2.2.2

theorem member {x : Block} (hit : x ∈ xs) :
    first ≤ x.addr.toNat ∧ x.stop ≤ last ∧ x.order < 32 ∧
      x.addr.toNat % chunkBytes x.order = 0 := by
  induction xs generalizing first with
  | nil => cases hit
  | cons a xs ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · have size := span h.2.2.2
      exact ⟨Nat.le_of_eq h.1.symm,by omega,h.2.1,h.2.2.1⟩
    obtain ⟨lower,upper,small,ok⟩ := ih h.2.2.2 rest
    exact ⟨Nat.le_trans (Nat.le_of_eq h.1.symm) (Nat.le_trans (Nat.le_of_lt a.lt) lower),
      upper,small,ok⟩

theorem sorted : xs.Pairwise (fun x y => x.stop ≤ y.addr.toNat) := by
  induction xs generalizing first with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (fun _ hit => (member h.2.2.2 hit).1) (ih h.2.2.2)

theorem distinct : (xs.map Block.addr).Nodup := distinctOfSorted h.sorted

theorem unique {x y : Block} (hx : x ∈ xs) (hy : y ∈ xs)
    (left : x.contains pos) (right : y.contains pos) : x = y :=
  uniqueOfSorted h.sorted hx hy left right

theorem lookup : first ≤ pos ∧ pos < last ↔ ∃ x ∈ xs, x.contains pos := by
  constructor
  · intro hit
    induction xs generalizing first with
    | nil => have eq : first = last := h; omega
    | cons x xs ih =>
      by_cases under : pos < x.stop
      · exact ⟨x,List.mem_cons_self,by rw [h.1]; exact hit.1,under⟩
      obtain ⟨y,mem,within⟩ := ih h.2.2.2 ⟨Nat.le_of_not_gt under,hit.2⟩
      exact ⟨y,List.mem_cons_of_mem x mem,within⟩
  rintro ⟨x,mem,beginAt,endAt⟩
  have ok := member h mem
  exact ⟨Nat.le_trans ok.1 beginAt,Nat.lt_of_lt_of_le endAt ok.2.1⟩

end Covers
end M0.Runtime.FrameAllocator.Lists
