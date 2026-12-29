import M0.Runtime.FrameAllocator.Probe.Locate

/-! The maximal order bypasses the probe. Otherwise a descriptor
outside the tracked range is a normal miss. A tracked address yields
a checked pointer and supplies the tag for the dynamic LD. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1250000

variable {s t : State} {lo id : PAddr} {k : Nat} {b : BootConfig}

theorem fieldAfter (small : k < 32) : ListId.counter.toNat + 8 ≤ (field k).toNat :=
  (by decide +kernel : ∀ i : Fin 32, ListId.counter.toNat + 8 ≤ (field i.val).toNat) ⟨k,small⟩

theorem active (h : Inputs s lo k) (small : k ≠ 31) :
    assigned b lo k = true ↔ Slot.Frame b (Buddy.buddyAddr lo k) := by
  simp only [assigned,bne_iff_ne.mpr small,Bool.and_eq_true,Bool.not_eq_true',
    Resolve.below,Resolve.above,decide_eq_false_iff_not,BitVec.not_lt,BitVec.not_le,true_and]
  exact ⟨fun r => ⟨r.1,r.2,Buddy.alignedAddr h.aligned h.small⟩,fun r => ⟨r.lower,r.upper⟩⟩

theorem approachRun (h : Search b s lo k id) :
    ∃ t, Early.run entry s (approach b lo k) imageBank =
        some (if assigned b lo k then ptrPC else exitPC,t) ∧
      Keeps s t ∧ Writes s.mem t.mem (physical Insert.dst) 16 ∧
      (assigned b lo k = true → t.regs.get 8 = Buddy.buddyVA k ∧
        Slot.Frame b (Buddy.buddyAddr lo k) ∧ Resolve.Found t.mem Insert.dst (Buddy.buddyAddr lo k)) := by
  unfold approach
  by_cases top : k = 31
  · subst k
    have off : assigned b lo 31 = false := by simp [assigned]
    rw [off]
    refine ⟨_,maxRun h.toInputs,?_,.refl _ _ _,by intro hit; contradiction⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [ite_eq_right top]
  obtain ⟨u,chooseRun,sel⟩ := choose h.toInputs top
  obtain ⟨v,exec,step⟩ := Resolve.run (callReady h sel)
  have first := Early.run_chain (Early.run_chain chooseRun (locateRun h.toInputs sel)) exec
  have ptr : v.regs.get 2 = Insert.sp :=
    (step.keeps _ (by decide)).trans ((sel.keeps _ (by decide)).trans h.sp)
  rcases step.result with ⟨f,result⟩ | ⟨no,result⟩
  · have yes := (active h.toInputs top).mpr f
    rw [yes]
    have out := seen sel step 0
    exact ⟨_,Early.run_chain first (statusRun (u := v) ptr result.1),out.keeps,out.writes,
      fun _ => ⟨out.list,f,result⟩⟩
  have off : assigned b lo k = false := Bool.eq_false_iff.mpr (fun hit =>
    no ((active h.toInputs top).mp hit))
  rw [off]
  have out := seen sel step 1
  exact ⟨_,Early.run_chain first (statusRun (u := v) ptr result.1),out.keeps,out.writes,
    by intro hit; contradiction⟩

end M0.Runtime.FrameAllocator.Probe
