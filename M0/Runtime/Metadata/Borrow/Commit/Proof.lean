import M0.Runtime.Metadata.Borrow.Commit.Calls
import M0.Runtime.Metadata.Borrow.Choose.Proof

namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL M0.Early Pools Allocation
open Reserve (Level)
open Choose (Lane pool pick)

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def sites (l : Level) (c : Cursors) :=
  if (c.step 4096).1.isSome then success l else failure

theorem covered (l : Level) (c : Cursors) : ∀ x ∈ Early.code (sites l c), x ∈ rowsAt l := by
  intro x hx
  unfold sites at hx
  split at hx
  · exact List.mem_append_left _ hx
  exact List.mem_append_right _ hx

variable {s t : State} {c : Cursors} {k : Lane} {l : Level}

private theorem successPost (l : Level) (h : Ready s c) (ok : pick c = some k) :
    Post s ⟨clearing l s.regs (pool c k).tail,changePool s.mem c⟩ c l := by
  refine ⟨rfl,footprint ..,?_,?_,?_,?_,?_⟩
  · rw [changePool,ok]
    exact (afterUpdate h k).2
  · intro i hi
    simp at hi
    simp [clearing,updated,RegMap.get,RegMap.set,hi]
  · intro a hit
    rw [Choose.step ok] at hit
    obtain rfl := Option.some.inj hit
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro a hit
    rw [Choose.step ok] at hit
    obtain rfl := Option.some.inj hit
    exact ⟨rfl,rfl⟩
  rw [Choose.step ok]
  simp

private theorem failurePost (l : Level) (h : Ready s c) (miss : pick c = none) :
    Post s ⟨failed s.regs,changePool s.mem c⟩ c l := by
  refine ⟨rfl,footprint ..,?_,?_,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
  · rw [changePool,miss]
    exact (release h.whole h.held).2
  · intro i hi
    simp at hi
    simp [failed,RegMap.get,RegMap.set,hi]
  all_goals simp [Choose.exhausted miss]

theorem run (l : Level) (h : Ready s c) :
    ∃ t, Early.run (Choose.dest l c) s (sites l c) imageBank = some (dest c,t) ∧ Post s t c l := by
  unfold Choose.dest sites dest
  cases ok : pick c with
  | none =>
    rw [Choose.exhausted ok]
    exact ⟨_,callPanic h ok,failurePost l h ok⟩
  | some k =>
    rw [Choose.step ok]
    exact ⟨_,callMemset l h ok,successPost l h ok⟩

theorem Post.fields {a : Arena} {f : CallFrame} (h : Post s t c l)
    (old : Fields a s.mem c.low.tail 1 c.high.tail f) :
    Fields a t.mem (c.step 4096).2.low.tail 0 (c.step 4096).2.high.tail f := by
  rw [h.mem,changePool]
  cases ok : pick c with
  | none =>
    rw [Choose.exhausted ok]
    exact old.unlock
  | some k =>
    rw [Choose.step ok]
    cases k
    · exact (old.commit (c.low.tail+4096)).unlock
    exact (old.commitHigh (c.high.tail+4096)).unlock

end M0.Runtime.Metadata.Borrow.Commit
