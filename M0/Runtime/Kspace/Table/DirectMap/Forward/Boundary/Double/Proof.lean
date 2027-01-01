import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double.Pop

/-! Account for both tag stores, both level stores, the stack spill
and the final position store. The resulting cursor has two empty tags. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr}

theorem finish (h : Ready s base sp start) :
    ∃ t, Early.run alignPC (shifted s sp start .base (.large .third))
        (sequence ++ write) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ Post s t base sp start := by
  have push := edits s sp
  have clearOne := Writes.store (pushed s sp).mem (physical base) 8 0
  have raiseOne := Writes.store (put (physical base) 8 0 (pushed s sp).mem)
    (physical (base+104)) 1 2
  have clearTwo := Writes.store (first s base sp start).mem (physical (base+16)) 8 0
  have raiseTwo := Writes.store (put (physical (base+16)) 8 0 (first s base sp start).mem)
    (physical (base+104)) 1 3
  have low := h.lowStack
  have middle := h.lowSecond
  have value := h.lowValue
  have high := h.lowLevel
  have current := h.lowCurrent
  have link : Read imageBank (result s base sp start).mem (sp + (-8)) 8 (s.regs.get 1) := by
    have keep := raiseOne.keep (clearOne.keep (same h.free _) (.inr low)) (.inr (by omega))
    exact ⟨h.ok,raiseTwo.keep (clearTwo.keep keep (.inr (by omega))) (.inr (by omega))⟩
  have free : Has (result s base sp start).mem (physical (base+80)) 8 :=
    raiseTwo.has (clearTwo.has (raiseOne.has (clearOne.has (push.has ⟨_,h.value.2⟩))))
  obtain ⟨t,path,out⟩ := Return.run (result s base sp start) base (advanceAt start .base)
    sp (s.regs.get 1) h.cursor rfl rfl link h.value.1 free (.inr h.below)
  refine ⟨t,Early.run_chain (runSequence h) path,out.stack,out.ra,out.read,?_,
    ⟨_,_,_,_,_,push,clearOne,raiseOne,clearTwo,raiseTwo,out.writes⟩,?_,?_,?_,?_⟩
  · intro k hk
    exact (out.keeps k (fun hit => hk (List.mem_append_left
      ([5,11,12,13,14,15,16,17] : List (BitVec 5)) hit))).trans (preserved _ _ _ _ k hk)
  · have empty := same (push.has ⟨_,h.active.2⟩) 0
    have firstEmpty := clearTwo.keep (raiseOne.keep empty (.inr (by omega))) (.inr middle)
    exact ⟨h.active.1,out.writes.keep (raiseTwo.keep firstEmpty (.inr (by omega))) (.inr (by omega))⟩
  · have empty := same (raiseOne.has (clearOne.has (push.has ⟨_,h.secondActive.2⟩))) 0
    exact ⟨h.secondActive.1,out.writes.keep (raiseTwo.keep empty (.inr (by omega))) (.inr value)⟩
  · have level := same (clearTwo.has (raiseOne.has (clearOne.has (push.has ⟨_,h.level.2⟩)))) 3
    exact ⟨h.level.1,out.writes.keep level (.inl high)⟩
  have was := push.keep h.current.2 (.inl (by omega))
  have lower := raiseOne.keep (clearOne.keep was (.inl (by omega))) (.inl current)
  have upper := raiseTwo.keep (clearTwo.keep lower (.inl (by omega))) (.inl current)
  exact ⟨h.current.1,out.writes.keep upper (.inl (by omega))⟩

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
