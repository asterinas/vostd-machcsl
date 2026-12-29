import M0.Runtime.Metadata.Borrow.Allocate.Spec
import M0.Runtime.Metadata.Borrow.Commit.Link

/-! Compose the selected slow or fast path with its exit. All cases use
the same postcondition, including an exhausted high cursor. -/
namespace M0.Runtime.Metadata.Borrow.Allocate
open MachCSL M0.Early Pools Allocation
open Reserve (Level)

def sites (l : Level) (c : Cursors) := Choose.sites l c ++ Commit.sites l c

theorem covered (l : Level) (c : Cursors) : ∀ x ∈ Early.code (sites l c), x ∈ rowsAt l := by
  intro x hx
  unfold sites Early.code at hx
  rw [List.map_append] at hx
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp (Choose.covered l c x) (Commit.covered l c x))

variable {s t u : State} {c : Cursors} {l : Level} {a : Arena} {f : CallFrame}

theorem postOf (picked : Choose.Post s t c) (committed : Commit.Post t u c l) :
    Post s u c l := by
  refine ⟨by rw [committed.mem,picked.mem],by rw [← picked.mem]; exact committed.writes,
    committed.unlocked,?_,committed.memset,committed.page,committed.panic⟩
  intro i hi
  refine (committed.keeps i hi).trans (picked.keeps i ?_)
  simp at hi
  simp [hi]

theorem run (l : Level) (h : Choose.Ready s c)
    (fields : Fields a s.mem c.low.tail 1 c.high.tail f)
    (linear : s.regs.get 23 = Setup.direct) :
    ∃ u, Early.run (Reserve.lowPC l) s (sites l c) imageBank = some (dest c,u) ∧ Post s u c l := by
  obtain ⟨t,check,picked⟩ := Choose.run l h
  obtain ⟨u,exec,done⟩ := Commit.run l (Commit.afterChoose h fields linear picked)
  exact ⟨u,Early.run_chain check exec,postOf picked done⟩

end M0.Runtime.Metadata.Borrow.Allocate
