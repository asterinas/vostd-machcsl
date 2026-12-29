import M0.Runtime.FrameAllocator.Chunk.Partner
import M0.Runtime.FrameAllocator.Lists.Model

/-! At a split cursor each old head records a maximal greedy choice.
The historical range either stops before the current cursor or is a
suffix of the interval being split. This witness rules out coalescing
without assuming that the order or the buddy descriptor is empty. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL
open Buddy (order buddyAddr chunkBytes)

set_option maxHeartbeats 1000000

def Prefix (model : Lists.Model) (cursor stop : PAddr) : Prop :=
  ∀ ⦃k a⦄, a ∈ model.heads k → ∃ old,
    Buddy.Range a old ∧ order a old = k ∧
    a.toNat + chunkBytes k ≤ cursor.toNat ∧
    (a.toNat + old.toNat < cursor.toNat ∨ a.toNat + old.toNat = stop.toNat)

namespace Prefix
variable {model : Lists.Model} {lo bytes stop first last a : PAddr} {k : Nat}

theorem initial : Prefix .initial lo stop := by
  intro _ _ h
  cases h

variable (h : Prefix model lo stop)
include h

theorem earlier (mem : a ∈ model.heads k) : a < lo := by
  obtain ⟨_,_,_,before,_⟩ := h mem
  have pos := chunkPos k
  rw [BitVec.lt_def]
  omega

theorem other (range : Buddy.Range lo bytes) (same : lo.toNat + bytes.toNat = stop.toNat) :
    buddyAddr lo (order lo bytes) ∉ model.heads (order lo bytes) := by
  intro mem
  obtain ⟨_,choice,equal,_,endpoint⟩ := h mem
  rw [← same] at endpoint
  exact cannotMerge choice range equal (h.earlier mem) endpoint rfl

theorem add (range : Buddy.Range lo bytes) (same : lo.toNat + bytes.toNat = stop.toNat) :
    Prefix (model.add lo (order lo bytes)) (following lo bytes) stop := by
  have moved := (progress range).step
  intro k a mem
  have step : lo.toNat ≤ (following lo bytes).toNat := by omega
  have old (prior : a ∈ model.heads k) : ∃ n, Buddy.Range a n ∧ order a n = k ∧
      a.toNat + chunkBytes k ≤ (following lo bytes).toNat ∧
      (a.toNat + n.toNat < (following lo bytes).toNat ∨ a.toNat + n.toNat = stop.toNat) := by
    obtain ⟨n,ok,eq,before,endpoint⟩ := h prior
    exact ⟨n,ok,eq,Nat.le_trans before step,by omega⟩
  change a ∈ (if order lo bytes = k then lo :: model.heads (order lo bytes)
    else model.heads k) at mem
  split at mem
  · rename_i hk
    subst k
    rcases List.mem_cons.mp mem with rfl | previous
    · exact ⟨bytes,range,rfl,Nat.le_of_eq moved.symm,.inr same⟩
    exact old previous
  exact old mem

theorem resume (done : lo = stop) (gap : stop < first) :
    Prefix model first last := by
  intro k a mem
  obtain ⟨n,ok,eq,before,endpoint⟩ := h mem
  subst lo
  rw [BitVec.lt_def] at gap
  exact ⟨n,ok,eq,by omega,.inl (by omega)⟩

end Prefix
end M0.Runtime.FrameAllocator.Chunk
