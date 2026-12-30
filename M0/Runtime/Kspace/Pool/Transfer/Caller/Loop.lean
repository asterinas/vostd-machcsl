import M0.Runtime.Kspace.Pool.Transfer.Caller.Advance

/-! One local insertion for each consecutive 512 MiB chunk. The
counter is one-based, so the final iteration exits at exactly the
power of two determined by the original order. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {α : Type} {w : Model α} {x y : α} {r : RegMap} {s : State} {d k i n : Nat}
    {a : PAddr} {again : Bool}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} (m : Machine p w)
include m

theorem loopPath (h : Iteration w x d k r s a i) (room : Room w.reserve d k)
    (small : k < 32) (send : Series w x a n y)
    (len : i + n = 2^(k-17) + 1) (remaining : 0 < n) :
    ∃ t, Exec p loopPC s (jumpPc (r.get 1)) t ∧ Result w y d r s.mem t := by
  induction send generalizing s i with
  | done => omega
  | @step x y z a n one rest ih =>
    obtain ⟨u,call,back,edit⟩ := insertPath m h room one
    obtain ⟨v,nextIndex,step,mem⟩ := advancePath m back small (by omega)
    have update : Effect s.mem v.mem d := by rw [mem]; exact edit
    by_cases last : n = 0
    · subst n
      cases rest
      rw [stepPC,ite_eq_right (show ¬i < 2^(k-17) by omega)] at nextIndex
      obtain ⟨t,exit,result⟩ := lastPath m step.toLive
      exact ⟨t,(call.trans nextIndex).trans exit,result.before update⟩
    rw [stepPC,ite_eq_left (show i < 2^(k-17) by omega)] at nextIndex
    obtain ⟨t,more,result⟩ := ih step (by omega) (by omega)
    exact ⟨t,(call.trans nextIndex).trans more,result.before update⟩

theorem largePath (h : Reply w x d k r s again (some a)) (room : Room w.reserve d k)
    (small : k < 32) (big : 18 ≤ k) (aligned : a.toNat % Buddy.chunkBytes k = 0)
    (send : Series w x a (2^(k-17)) y) :
    ∃ t, Exec p (returnPC again) s (jumpPc (r.get 1)) t ∧ Result w y d r s.mem t := by
  obtain ⟨choose,accepted⟩ := select m h small
  rw [nextPC,ite_eq_right (Nat.not_lt.mpr big)] at choose
  have init := preparePath m accepted room small big aligned
  obtain ⟨start,edit⟩ := setup accepted room
  obtain ⟨t,calls,post⟩ := loopPath m start room small send (Nat.add_comm _ _)
    (Nat.pow_pos (by decide))
  exact ⟨t,(choose.trans init).trans calls,post.before edit⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
