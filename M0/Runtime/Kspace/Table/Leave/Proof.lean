import M0.Runtime.Kspace.Table.Leave.Spec
import M0.Runtime.Kspace.Table.Unlock.Proof
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Recover the stack frame across the two disjoint releases. Both
writes are above the boot stack. The second undoes the caller's
preemption-count increment in arithmetic modulo 2^32. -/
namespace M0.Runtime.Kspace.Table.Leave
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read)
open Pool.Transfer (Slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {r : RegMap} {s t : State} {a sp : PAddr} {x : BitVec 32}

theorem layout (d : Nat) (al : d % 8 = 0) (hi : d+112 ≤ initStackSize) :
    Layout (Stack.addr d) := by
  have area := Slots.area d 40 72 Next.tableSave al (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro c hit
  have slot := of_decide_eq_true (List.all_eq_true.mp area.ready _ (List.mem_map_of_mem hit))
  exact slot.2

theorem Saved.keep {m n : Memory} {q : PAddr} {len : Nat}
    (h : Saved r sp m) (l : Layout sp) (writes : Writes m n q len)
    (lo : initStackPA.toNat + initStackSize ≤ q.toNat) : Saved r sp n := by
  intro c hit
  have slot := List.all_eq_true.mp l c hit
  simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at slot
  exact ⟨(h c hit).1,writes.keep (h c hit).2 (.inr (Nat.le_trans slot.2 lo))⟩

def loaded (s : State) (a : PAddr) := s.set 10 (Slot.va a 0)
def dropped (b : BootConfig) (s : State) (a : PAddr) :=
  Unlock.released (loaded s a) (Unlock.flag b a)
def called (b : BootConfig) (s : State) (a : PAddr) :=
  ((dropped b s a).set 1 (PcRel.upper callPC KA.decGuard)).set 1 resumePC
def returned (r : RegMap) (t : State) (a : PAddr) : State :=
  ⟨Callee.Epilogue.result Next.tableSave r (t.regs.set 10 (Slot.va a 0)),t.mem⟩

theorem readRun (h : Ready b r s a sp x) :
    Early.run entry s readRoot imageBank = some (Unlock.entry .root,loaded s a) := by
  apply Instruction.link (ops := rv_ops% readRoot) (by kernel_rfl)
  erw [Segment.deref h.root (by exact h.stack)]
  rfl

theorem unlockReady (h : Ready b r s a sp x) : Unlock.Ready b (loaded s a) a .root :=
  ⟨h.frame,rfl,h.byte⟩

theorem callRun (b : BootConfig) (s : State) (a : PAddr) :
    Early.run callPC (dropped b s a) call imageBank = some (KA.decGuard,called b s a) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [PadIntegral.core 1 (PcRel.upper callPC KA.decGuard)]
  kernel_rfl

theorem releaseReady (p : Plan b) (h : Ready b r s a sp x) :
    Borrow.Guard.Ready (x+1) (called b s a) :=
  ⟨h.guard.covered,other h.guard.word (.inr (Nat.le_trans h.below (Unlock.flag_high h.frame p))) _⟩

theorem restoredCount (x : BitVec 32) : Borrow.Guard.changed .leave (x+1) = x := by
  change x + (1 : BitVec 32) + (-1) = x
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

abbrev Released (b : BootConfig) (s t : State) (a : PAddr) (x : BitVec 32) :=
  Borrow.Guard.PostAt .leave (x+1) (called b s a) t

theorem keeps (out : Released b s t a x) (k : BitVec 5) (hk : k ∉ [1,10,11,12]) :
    t.regs.get k = s.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨j,l,m,n⟩ := hk
  simp only [out.regs,Borrow.Guard.resultAt,Borrow.Guard.addressRegsAt,called,dropped,
    Unlock.released,loaded,State.set,RegMap.get,RegMap.set,ite_eq_right j,ite_eq_right l,
    ite_eq_right m,ite_eq_right n]

theorem registers (p : Plan b) (h : Ready b r s a sp x) (out : Released b s t a x) :
    Saved r sp t.mem := by
  have root := Unlock.post (s := loaded s a) h.byte
  have lo := Nat.le_trans h.above (Nat.le_trans (Nat.le_add_right _ 4)
    (Nat.le_trans h.below (Unlock.flag_high h.frame p)))
  exact (h.saved.keep h.layout root.writes lo).keep h.layout out.writes h.above

theorem popRun (p : Plan b) (h : Ready b r s a sp x) (out : Released b s t a x) :
    Early.run resumePC t (pass ++ pop) imageBank = some (exitPC r,returned r t a) := by
  have value : t.regs.get 8 = Slot.va a 0 := (keeps out 8 (by decide)).trans h.parent
  have move : Early.run resumePC t pass imageBank = some (popPC,t.set 10 (Slot.va a 0)) := by
    apply Instruction.link (ops := rv_ops% pass) (by kernel_rfl)
    erw [PadIntegral.move (Slot.va a 0) (by exact value)]
    rfl
  have stack : (t.regs.set 10 (Slot.va a 0)).get 2 = sp :=
    (keeps out 2 (by decide)).trans h.stack
  refine run_chain move ?_
  exact Callee.Epilogue.run (r := r) (q := (t.set 10 (Slot.va a 0)).regs)
    (size := 112) (slots := Next.tableSave) (by kernel_rfl)
    (by erw [stack]; exact registers p h out)
    (by erw [stack]; exact h.oldSP) rfl

theorem post (p : Plan b) (h : Ready b r s a sp x) (out : Released b s t a x) :
    Post b r s (returned r t a) a x := by
  have root := Unlock.post (s := loaded s a) h.byte
  have count := out.updated
  rw [restoredCount] at count
  refine ⟨rfl,?_,?_,out.writes.keep root.word
    (.inl (Nat.le_trans h.below (Unlock.flag_high h.frame p))),count,_,root.writes,out.writes⟩
  · intro k hk
    unfold returned
    erw [Callee.Epilogue.regs,ite_eq_left]
    exact (by decide +kernel : ∀ i ∈ ([1,2,8,9,18,19,20,21,22,23] : List (BitVec 5)),
      i = 2 ∨ i ∈ Next.tableSave.map Prod.fst) k hk
  intro k hk
  have avoid := (by decide +kernel : ∀ i : BitVec 5, i ∉ [1,2,8,9,10,11,12,18,19,20,21,22,23] →
    ¬ (i = 2 ∨ i ∈ Next.tableSave.map Prod.fst) ∧ i ≠ 10 ∧ i ∉ [1,10,11,12]) k hk
  unfold returned
  erw [Callee.Epilogue.regs,ite_eq_right avoid.1]
  have eq := keeps out k avoid.2.2
  simp only [RegMap.get,RegMap.set,ite_eq_right avoid.2.1]
  exact eq

end M0.Runtime.Kspace.Table.Leave
