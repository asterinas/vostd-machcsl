import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double.Spec
import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Proof

/-! The second pop starts at the internal loop header. Its level,
tag and shift come from the first pop and the re-used index test.
Both iterations run exactly the same clear and raise instructions. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr}

abbrev first (s : State) (base sp start : PAddr) :=
  afterPop s base sp start .base (.large .third)

abbrev second (s : State) (base sp start : PAddr) :=
  Inside.checked (first s base sp start) (.large .second) (advanceAt start .base)

abbrev result (s : State) (base sp start : PAddr) :=
  popped (second s base sp start) base (.large .second) (.large .third)

abbrev initialGuard : Allowed .base (.large .third) := Or.inr rfl

theorem topGuard (h : Ready s base sp start) :
    AtGuard (second s base sp start) base (.large .second) (.large .third) := by
  have push := edits s sp
  have clearFirst := Writes.store (pushed s sp).mem (physical base) 8 0
  have raiseFirst :=
    Writes.store (put (physical base) 8 0 (pushed s sp).mem) (physical (base+104)) 1 2
  have low := h.lowStack
  have middle := h.lowSecond
  have value := h.lowValue
  have high := h.lowLevel
  have live := push.keep h.secondActive.2 (.inl (by omega))
  have active := raiseFirst.keep (clearFirst.keep live (.inl middle)) (.inr (by omega))
  have rank := same (clearFirst.has (push.has ⟨_,h.level.2⟩)) 2
  exact ⟨rfl,h.cursor,rfl,rfl,rfl,rfl,rfl,rfl,⟨h.secondActive.1,active⟩,h.level.1,rank⟩

def sequence := ((align ++ probe) ++ (clear ++ raise)) ++ (Inside.test ++ (clear ++ raise))

theorem runSequence (h : Ready s base sp start) :
    Early.run alignPC (shifted s sp start .base (.large .third)) sequence imageBank =
      some (writePC,result s base sp start) := by
  have ready := primed h.toReadyAt initialGuard h.active h.lowStack
  have edge := Inside.testRun (s := first s base sp start)
    (l := .large .second) (position := advanceAt start .base) (jump := false)
    rfl rfl (by rw [h.nextEdge]; decide +kernel)
  exact Early.run_chain
    (Early.run_chain (toPop h.toReadyAt initialGuard h.edge) (popRun ready))
    (Early.run_chain edge (popRun (topGuard h)))

theorem preserved (s : State) (base sp start : PAddr)
    (k : BitVec 5) (hk : k ∉ [1,2,5,11,12,13,14,15,16,17]) :
    (result s base sp start).regs.get k = s.regs.get k := by
  refine Eq.trans ?_ (Boundary.preserved s base sp start .base (.large .third) k hk)
  change _ = (second s base sp start).regs.get k
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨_,_,_,_,h₁₂,h₁₃,_,h₁₅,h₁₆,_⟩ := hk
  simp only [result,popped,raised,cleared,RegMap.get,RegMap.set,
    ite_eq_right h₁₂,ite_eq_right h₁₃,ite_eq_right h₁₅,ite_eq_right h₁₆]

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
