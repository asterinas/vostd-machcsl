import M0.Runtime.FrameAllocator.Release.Spec
import M0.Runtime.Format.Unlock.Proof

/-! The allocator's logger returns to a different stack and return PC
than the metadata logger. Both use the same verified byte release. -/
namespace M0.Runtime.FrameAllocator.Release
open MachCSL M0.Early Allocation Format.Console.Unlock
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

variable {s t u : State} {lo hi : PAddr}

theorem ready (ra : s.regs.get 1 = Feed.entry)
    (log : WriteLog.Post s t lo hi) (back : Returned t u) : Ready s u :=
  ⟨back.result.stack,(back.result.savedRegs 8 (by decide +kernel)).trans log.enter.serial,
    (back.result.savedRegs 9 (by decide +kernel)).trans log.enter.disabled,back.result.status,
    back.writes.keep log.locked (by decide +kernel),
    ⟨back.writes.keep log.saved.link (by decide +kernel),
      back.writes.keep log.saved.s0 (by decide +kernel),
      back.writes.keep log.saved.s1 (by decide +kernel)⟩,ra⟩

theorem run (h : Ready s u) (sep : NoShadow u.mem) :
    ∃ v, Early.run entry u sites imageBank = some (Feed.entry,v) ∧ Post s u v := by
  obtain ⟨byte,serial⟩ := releaseWordAt sep h.serial
  have link := h.saved.link
  rw [h.ra] at link
  have step := runAt (caller := Take.stack) (ra := Feed.entry) (fp := s.regs.get 8)
    (saved := s.regs.get 9) h.sp (by decide +kernel) (by decide +kernel)
    h.port h.disabled h.ok byte
    ⟨by decide +kernel,other link (by decide +kernel) _⟩
    ⟨by decide +kernel,other h.saved.s0 (by decide +kernel) _⟩
    ⟨by decide +kernel,other h.saved.s1 (by decide +kernel) _⟩
  refine ⟨_,step,rfl,rfl,rfl,rfl,?_,serial,
    (Writes.store u.mem lockByte 1 0).widen (by decide +kernel) (by decide +kernel)⟩
  intro k diff
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at diff
  obtain ⟨a,b,c,d⟩ := diff
  simp only [restored,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d]

end M0.Runtime.FrameAllocator.Release
