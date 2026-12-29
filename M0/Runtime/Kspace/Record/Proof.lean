import M0.Runtime.Kspace.Record.Save
import M0.Runtime.Kspace.Record.Message

/-! Chain the caller, page-table prologue and logging branch. The
logger record lies below the register save area. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 180000

private theorem assemble {s : State} {m : Memory} (h : Ready s)
    (fields : WriteLog.Place.Static m fmt len)
    (record : Writes (savedMem s) m (physical ptr) 69) :
    Post s ⟨assembled (preparedRegs (checked s.regs)),m⟩ := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,(savedSlots h).keep record,fields,_,writes s,record⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f,g,j⟩ := hk
  simp only [assembled,preparedRegs,checked,pushed,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e,ite_eq_right f,
    ite_eq_right g,ite_eq_right j]

private theorem chain {s q t : State}
    (left : Early.run entry s start imageBank = some (bodyPC,q))
    (right : Early.run bodyPC q (header ++ body) imageBank = some (KA.writeLog,t)) :
    Early.run entry s sites imageBank = some (KA.writeLog,t) := by
  rw [sites,List.append_assoc (caller ++ save ++ test)]
  exact Early.run_chain left right

theorem run {s : State} (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (KA.writeLog,t) ∧ Post s t := by
  have space : Walk.StackSpace (savedMem s) := fun hit => (writes s).has (h.space hit)
  obtain ⟨tail,fields,record⟩ := message (r := checked s.regs) space rfl rfl
  exact ⟨_,chain (startRun h) tail,assemble h fields record⟩

end M0.Runtime.Kspace.Record
