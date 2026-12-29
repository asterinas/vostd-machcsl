import M0.Runtime.FrameAllocator.Resolve.Proof

namespace M0.Runtime.FrameAllocator.Resolve
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open FrameMeta (trackedStart)

set_option maxRecDepth 65536
set_option maxHeartbeats 1250000

variable {s : State} {b : BootConfig} {dst a ra : PAddr}

theorem trace_hit (f : Slot.Frame b a) : trace b a = sites false false := by
  simp [trace,below,above,BitVec.not_lt.mpr f.lower,BitVec.not_le.mpr f.upper]

theorem run (h : Ready b s dst a ra) :
    ∃ t, Early.run entry s (trace b a) imageBank = some (ra,t) ∧ Post b s t dst a := by
  have first := checkLower h
  unfold trace sites
  by_cases left : a < trackedStart b
  · have no : ¬Slot.Frame b a := fun f => (BitVec.not_lt.mpr f.lower) left
    obtain ⟨exec,post⟩ := onMiss (trackedStart b) h no
    simp only [below,decide_eq_true left,ite_true] at first ⊢
    exact ⟨_,Early.run_chain first exec,post⟩
  have second := checkUpper h
  simp only [below,decide_eq_false left,Bool.false_eq_true,ite_false] at first ⊢
  by_cases right : b.limit ≤ a
  · have no : ¬Slot.Frame b a := fun f => (BitVec.not_le.mpr f.upper) right
    obtain ⟨exec,post⟩ := onMiss b.limit h no
    simp only [above,decide_eq_true right,ite_true] at second ⊢
    exact ⟨_,Early.run_chain first (Early.run_chain second exec),post⟩
  have f : Slot.Frame b a := ⟨BitVec.not_lt.mp left,BitVec.not_le.mp right,h.aligned⟩
  obtain ⟨exec,post⟩ := onHit h f
  simp only [above,decide_eq_false right,Bool.false_eq_true,ite_false] at second ⊢
  exact ⟨_,Early.run_chain first (Early.run_chain second exec),post⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready b s dst a ra) :
    (contract (GF := GF) cpu b s dst a ra).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Resolve
