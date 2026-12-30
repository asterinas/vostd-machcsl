import M0.Runtime.Kspace.Pool.Transfer.Caller.Miss

/-! Execute the first recursive call using a new frame. Its restored
registers establish the loop invariant for the second call in the
original frame. Both calls consume the model returned by their
predecessor and preserve the caller's saved stack suffix. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {α : Type} {w : Model α} {x y z : α} {r : RegMap} {s t : State} {d k : Nat}
    {again : Bool}

theorem childReady (h : Missed w x d k r s) (room : Room w.reserve d k) (small : k < 32)
    (lo : 2 ≤ k) :
    let u := child s w.src w.dst k
    Ready w x (d-64) (k-1) u ∧ Active w x d (k-1) r u true := by
  have stack := h.stack.trans room.frame.position
  have current := h.toLive.change (t := child s w.src w.dst k) rfl rfl (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  exact ⟨⟨⟨stack,rfl,rfl,rfl⟩,by omega,room.child (by omega),h.space,h.holds⟩,
    current,h.src,h.dst,rfl,fun _ =>
      ⟨h.limit,by rw [show k-1+2 = k+1 by omega]; exact h.count lo⟩⟩

theorem Active.afterChild (h : Active w x d k r s true)
    (room : Room w.reserve d k) (post : Post w y (d-64) s t) : Active w y d k r t true :=
  ⟨h.toLive.back room post,(post.regs 19 (by decide)).trans h.src,
    (post.regs 8 (by decide)).trans h.dst,(post.regs 9 (by decide)).trans h.order,
    fun _ => ⟨(post.regs 20 (by decide)).trans (h.count rfl).1,
      (post.regs 21 (by decide)).trans (h.count rfl).2⟩⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF}

def Runs (p : Program GF) (w : Model α) (x : α) (k : Nat) (y : α) :=
  ∀ {d : Nat} {r : RegMap} {s : State} {again : Bool},
    Enter w x d k r s again → Room w.reserve d k → k < 32 →
    ∃ t, Exec p (entryPC again) s (jumpPc (r.get 1)) t ∧ Result w y d r s.mem t

theorem pairPath (m : Machine p w) (h : Reply w x d k r s again none)
    (room : Room w.reserve d k) (small : k < 32) (lo : 2 ≤ k)
    (one : Runs p w x (k-1) y) (two : Runs p w y (k-1) z) :
    ∃ t, Exec p (returnPC again) s (jumpPc (r.get 1)) t ∧ Result w z d r s.mem t := by
  obtain ⟨u,miss,step,mem⟩ := missPath m h small
  rw [failedPC,ite_eq_left lo] at miss
  have recCall := m.linear (predRun (step.count lo) step.src step.dst (by omega)) (by
    intro i hi
    simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
    grind only)
  obtain ⟨ready,active⟩ := childReady step room small lo
  obtain ⟨v,first,back⟩ := one (.first ready) ready.room ready.small
  have ra : jumpPc ((child u w.src w.dst k).regs.get 1) = resumePC := by
    change jumpPc resumePC = resumePC
    decide +kernel
  rw [ra] at first
  have lower := room.less (Nat.sub_le k 1)
  have retry := active.afterChild (y := y) (t := v) lower ⟨back.regs,back.effect,back.holds⟩
  obtain ⟨t,second,done⟩ := two (.later retry) lower ready.small
  have effect : Effect u.mem v.mem d := back.effect.weaken (by omega)
  exact ⟨t,((miss.trans recCall).trans first).trans second,
    done.before (by rw [← mem]; exact effect)⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
