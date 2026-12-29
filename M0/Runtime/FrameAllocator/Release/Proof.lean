import M0.Runtime.FrameAllocator.Release.Spec
import M0.Runtime.Format.Unlock.Proof

/-! Both callers restore their own stack and return address after
the same verified byte release. -/
namespace M0.Runtime.FrameAllocator.Release
open MachCSL M0.Early Allocation Format.Console.Unlock
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

variable {d : WriteLog.Place} {s t u : State} {lo hi : PAddr}

theorem ready (ra : s.regs.get 1 = d.ra)
    (log : WriteLog.Post s t lo hi d) (back : Returned t u d) : Ready s u d :=
  ⟨back.result.stack,(back.result.savedRegs 8 (by cases d <;> decide +kernel)).trans log.enter.serial,
    (back.result.savedRegs 9 (by cases d <;> decide +kernel)).trans log.enter.disabled,back.result.status,
    back.writes.keep log.locked (by cases d <;> decide +kernel),
    ⟨back.writes.keep log.saved.link (by cases d <;> decide +kernel),
      back.writes.keep log.saved.s0 (by cases d <;> decide +kernel),
      back.writes.keep log.saved.s1 (by cases d <;> decide +kernel)⟩,ra⟩

theorem run (h : Ready s u d) (sep : NoShadow u.mem) :
    ∃ v, Early.run entry u sites imageBank = some (d.ra,v) ∧ Post s u v d := by
  obtain ⟨byte,serial⟩ := releaseWordAt sep h.serial
  have link := h.saved.link
  rw [h.ra] at link
  have step := runAt (caller := d.caller) (ra := d.ra) (fp := s.regs.get 8)
    (saved := s.regs.get 9) h.sp (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
    h.port h.disabled h.ok byte
    ⟨by cases d <;> decide +kernel,other link (by cases d <;> decide +kernel) _⟩
    ⟨by cases d <;> decide +kernel,other h.saved.s0 (by cases d <;> decide +kernel) _⟩
    ⟨by cases d <;> decide +kernel,other h.saved.s1 (by cases d <;> decide +kernel) _⟩
  refine ⟨_,step,rfl,rfl,rfl,rfl,?_,serial,
    (Writes.store u.mem lockByte 1 0).widen (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)⟩
  intro k diff
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at diff
  obtain ⟨a,b,c,f⟩ := diff
  simp only [restored,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right f]

end M0.Runtime.FrameAllocator.Release
