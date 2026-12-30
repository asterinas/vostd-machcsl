import M0.Runtime.Kspace.Pool.Transfer.Global.Spec

/-! Relate the functional result to the list heads, including the
distinction between the popped head and the new right-half heads.
Only orders that had no label may consume fresh IDs. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Serve (block current granted)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {m : Model} {s t : State} {d req k : Nat} {a y : PAddr}

theorem head (small : req < 32) (hit : granted m req) :
    ∃ xs, m.heads (selected m req) = block m req :: xs := by
  have ne := GlobalSearch.selected_nonempty small hit
  unfold Serve.block
  cases eq : m.heads (selected m req) with
  | nil => contradiction
  | cons a xs => exact ⟨_,rfl⟩

theorem member (small : req < 32) (hit : granted m req) :
    block m req ∈ m.heads (selected m req) := by
  obtain ⟨_,eq⟩ := head small hit
  rw [eq]; exact List.mem_cons_self

theorem Outside.before (old : Outside (current m req) y) (small : req < 32)
    (different : granted m req → block m req ≠ y) : Outside m y := by
  by_cases hit : granted m req
  · obtain ⟨xs,eq⟩ := head small hit
    rw [Serve.current,ite_eq_left hit] at old
    exact Success.Unlisted.before old eq (different hit)
  rw [Serve.current,ite_eq_right hit] at old
  exact old

structure Advanced (m n : Model) (cost : Nat) : Prop where
  monotone : m.source.toNat ≤ n.source.toNat
  upper : n.source.toNat ≤ m.source.toNat + cost
  labels : ∀ i, n.tag i = m.tag i ∨ m.source.toNat ≤ (n.tag i).toNat

theorem Advanced.distribute (a : PAddr) (cost : m.source.toNat + (k-req) ≤ 2^63-1) :
    Advanced m (Split.distribute a req k m) (k-req) := by
  induction k generalizing m with
  | zero => exact ⟨Nat.le_refl _,Nat.le_add_right ..,fun _ => .inl rfl⟩
  | succ i ih =>
    rw [Split.distribute]
    split
    · rename_i lo
      have step : m.source.toNat ≤ (Stock.insert m (Split.right a i) i).source.toNat ∧
          (Stock.insert m (Split.right a i) i).source.toNat ≤ m.source.toNat+1 := by
        simp only [Stock.insert]
        split
        · rw [BitVec.toNat_add,show (1:PAddr).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      have nextStep := ih (m := Stock.insert m (Split.right a i) i) (by omega)
      refine ⟨Nat.le_trans step.1 nextStep.monotone,by have := nextStep.upper; omega,?_⟩
      intro j
      rcases nextStep.labels j with old | new
      · rw [old]; simp only [Stock.insert]; split
        · exact .inr (Nat.le_refl _)
        exact .inl rfl
      exact .inr (Nat.le_trans step.1 new)
    exact ⟨Nat.le_refl _,Nat.le_add_right ..,fun _ => .inl rfl⟩

theorem Ready.advanced (h : Ready b m d req s) :
    Advanced m (current m req) (selected m req - req) := by
  rw [Serve.current]
  split
  · rename_i hit
    have nextStep := Advanced.distribute (m := Stock.pop m (selected m req))
      (req := req) (k := selected m req) (block m req) (h.room hit)
    exact ⟨nextStep.monotone,nextStep.upper,nextStep.labels⟩
  exact ⟨Nat.le_refl _,Nat.le_add_right ..,fun _ => .inl rfl⟩

namespace Post
variable (post : Post b m d req s t)
include post

theorem zero (small : req < 32) (frame : Slot.Frame b y)
    (out : Outside (current m req) y)
    (old : Outside m y → Word s.mem (Slot.pa b y 7) 8 0) :
    Word t.mem (Slot.pa b y 7) 8 0 := by
  by_cases ne : granted m req → block m req ≠ y
  · have before := out.before small ne
    exact post.copy frame before (.inr out) (old before) (by decide)
  simp only [Classical.not_imp,ne_eq,Classical.not_not] at ne
  rw [← ne.2]; exact (post.released ne.1).unlinked

theorem single (small : req < 32) (old : Stock.Stored b s.mem m) :
    Stock.Stored b t.mem (current m req) :=
  ⟨post.lists,fun frame out => post.zero small frame out (old.outside frame)⟩

theorem shared {q n x} (word : Word s.mem q n x)
    (ok : Shared q n := by unfold Shared; decide +kernel) : Word t.mem q n x := post.keep word ok

theorem dispatch (old : Finish.Dispatch s.mem) : Finish.Dispatch t.mem :=
  ⟨post.shared old.destructor,post.shared old.callback⟩

theorem pub (old : Track.Published (Track.region b) s.mem) :
    Track.Published (Track.region b) t.mem :=
  ⟨post.shared old.beginAt,post.shared old.endAt⟩

end Post
end M0.Runtime.Kspace.Pool.Transfer.Global
