import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Pop

/-! The second index check uses the same advanced address. Its
instructions are shared with the first check, so the code window
contains a single copy of each PC. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr} {l g : Page}

def retry (l g : Page) := if repeatTest l g then Inside.test else []

def rechecked (s : State) (start : PAddr) (l g : Page) :=
  if repeatTest l g then Inside.checked s (parent l) (advanceAt start l) else s

abbrev atWrite (s : State) (base sp start : PAddr) (l g : Page) :=
  rechecked (afterPop s base sp start l g) start l g

theorem backRun (h : ReadyAt s base sp start l g) :
    Early.run (nextPC l g) (afterPop s base sp start l g) (retry l g) imageBank =
      some (writePC,atWrite s base sp start l g) := by
  rcases h.guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · have ne : Check.shiftedLevel (.large .second) (advanceAt start .base) &&& 511 ≠ 0 :=
      (show _ → _ from h.inside) rfl
    exact Inside.testRun (s := afterPop s base sp start .base (.large .third))
      (l := .large .second) (position := advanceAt start .base) (jump := true)
      rfl rfl (by simpa [bcond] using ne)
  rfl

theorem rechecked.mem (s : State) (start : PAddr) (l g : Page) :
    (rechecked s start l g).mem = s.mem := by
  unfold rechecked
  split <;> rfl

theorem rechecked.get (s : State) (start : PAddr) (l g : Page)
    (k : BitVec 5) (other : k ≠ 13) :
    (rechecked s start l g).regs.get k = s.regs.get k := by
  unfold rechecked
  split
  · simp only [Inside.checked,State.set,RegMap.get,RegMap.set,ite_eq_right other]
  rfl

theorem preserved (s : State) (base sp start : PAddr) (l g : Page)
    (k : BitVec 5) (hk : k ∉ [1,2,5,11,12,13,14,15,16,17]) :
    (atWrite s base sp start l g).regs.get k = s.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨_,h₂,h₅,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇⟩ := hk
  rw [atWrite,rechecked.get _ _ _ _ k h₁₃]
  simp only [afterPop,popped,raised,cleared,atPop,Inside.probed,Inside.checked,Inside.configured,
    aligned,shifted,prepared,loaded,sized,pushed,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₂,ite_eq_right h₅,ite_eq_right h₁₁,ite_eq_right h₁₂,ite_eq_right h₁₃,
    ite_eq_right h₁₄,ite_eq_right h₁₅,ite_eq_right h₁₆,ite_eq_right h₁₇]

theorem finish (h : ReadyAt s base sp start l g) :
    ∃ t, Early.run alignPC (shifted s sp start l g)
        (((align ++ probe) ++ (clear ++ raise)) ++ (retry l g ++ write)) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ PostAt s t base sp start l g := by
  have push := edits s sp
  have tag := Writes.store (pushed s sp).mem (physical (guardAddr base l)) 8 0
  have bump := Writes.store (put (physical (guardAddr base l)) 8 0 (pushed s sp).mem) (physical (base+104)) 1 (parent l).level
  have low := h.lowStack
  have v := h.lowValue
  have hi := h.lowLevel
  have c := h.lowCurrent
  have link : Read imageBank (atWrite s base sp start l g).mem (sp + (-8)) 8 (s.regs.get 1) := by
    rw [atWrite,rechecked.mem]
    exact ⟨h.ok,bump.keep (tag.keep (same h.free _) (.inr low)) (.inr (by omega))⟩
  have free : Has (atWrite s base sp start l g).mem (physical (base+80)) 8 := by
    rw [atWrite,rechecked.mem]
    exact bump.has (tag.has (push.has ⟨_,h.value.2⟩))
  obtain ⟨t,path,out⟩ := Return.run (atWrite s base sp start l g) base (advanceAt start l)
    sp (s.regs.get 1)
    ((rechecked.get _ _ _ _ _ (by decide : (10 : BitVec 5) ≠ 13)).trans h.cursor)
    (rechecked.get _ _ _ _ _ (by decide : (11 : BitVec 5) ≠ 13))
    (rechecked.get _ _ _ _ _ (by decide : (2 : BitVec 5) ≠ 13))
    link h.value.1 free (.inr h.below)
  have update := out.writes
  rw [atWrite,rechecked.mem] at update
  refine ⟨t,Early.run_chain (Early.run_chain (toPop h.toReadyAt h.guard h.edge)
      (popRun (primed h.toReadyAt h.guard h.active h.lowStack))) (Early.run_chain (backRun h) path),
    out.stack,out.ra,out.read,?_,⟨_,_,_,push,tag,bump,update⟩,?_,?_,?_⟩
  · intro k hk
    exact (out.keeps k (fun hit => hk (List.mem_append_left
      ([5,11,12,13,14,15,16,17] : List (BitVec 5)) hit))).trans (preserved _ _ _ _ _ _ k hk)
  · have empty := same (push.has ⟨_,h.active.2⟩) 0
    exact ⟨h.active.1,update.keep (bump.keep empty (.inr (by omega))) (.inr v)⟩
  · have level := same (tag.has (push.has ⟨_,h.level.2⟩)) (parent l).level
    exact ⟨h.level.1,update.keep level (.inl hi)⟩
  have original := push.keep h.current.2 (.inl (by omega))
  exact ⟨h.current.1,update.keep (bump.keep (tag.keep original (.inl (by omega))) (.inl c))
    (.inl (by omega))⟩

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
