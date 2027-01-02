import M0.Runtime.Late.Rcu.Spec

/-! Each saved word is backed by an actual store. Expose the write
footprint so that the caller can carry the Once word into LR/SC. -/
namespace M0.Runtime.Late.Rcu
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable {s : State} {sp : PAddr}

theorem Ready.afterFirst (h : Ready s sp) : Writable (saved s sp).mem (s0Slot sp) :=
  { h.second with word := h.second.word.put (phys (raSlot sp)) 8 (s.regs.get 1) }

theorem Ready.post (h : Ready s sp) : Post s (result s sp) sp := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact Allocation.other (Allocation.same h.first.word (s.regs.get 1)) h.separate (s.regs.get 8)
  · exact Allocation.same h.afterFirst.word (s.regs.get 8)
  exact ⟨(saved s sp).mem,Writes.store _ _ _ (s.regs.get 1),Writes.store _ _ _ (s.regs.get 8)⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem pushFrame (h : Ready s sp) :
    Retires (GF := GF) cpu c push.op.ast KA.rcuSlow (push.npc KA.rcuSlow) savePC s (pushed s sp) K := by
  have op := execSpecF_addi (GF := GF) cpu (.own 1) c KA.rcuSlow savePC (-144) 2 2 (by decide) s.regs
  rw [h.stack] at op
  rw [show push.op.ast = .ITYPE (-144,.Regidx 2,.Regidx 2,.ADDI) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem store64 [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (pc : PAddr) (i : Binary.Row) (rt : Binary.Reg) (off : BitVec 12)
    (va : PAddr) (h : Writable s.mem va)
    (ast : i.op.ast = .STORE (off,.Regidx rt,.Regidx 2,8))
    (eq : s.regs.get 2 + off.signExtend 64 = va) :
    Retires (GF := GF) cpu c i.op.ast pc (i.npc pc) (i.npc pc) s (stored s va rt) K := by
  obtain ⟨old,before⟩ := h.word
  have op := execSpecF_sdMapped cpu c false root hc.hok K a.token pc (i.npc pc)
    off 2 rt s.regs (phys va) old (by rw [eq]; exact h.aligned) (BootWindow.ram h.ram)
    h.offset (by rw [eq]; exact a.write _ h.inImage)
  have mem := Early.access_own (GF := GF) (m := s.mem) (a := phys va) (n := 8)
    (w := old) (v := some (s.regs.get rt)) (Allocation.write_ok before (s.regs.get rt))
  rw [ast]
  exact op.memAccess mem

theorem keepObject (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c copy.op.ast movePC (copy.npc movePC)
      maskPC (spilled s sp) (moved s sp) K := by
  have op := execSpecF_add (GF := GF) cpu (.own 1) c movePC maskPC 8 0 10
    (by decide) (spilled s sp).regs
  rw [show (spilled s sp).regs.get 0 = 0#64 by rfl,BitVec.zero_add] at op
  rw [show copy.op.ast = .RTYPE (.Regidx 10,.Regidx 0,.Regidx 8,.ADD) by rfl]
  exact (op.frame (owns (spilled s sp).mem)).frameL K

theorem setMask (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c mask.op.ast maskPC (mask.npc maskPC)
      fieldPC (moved s sp) (masked s sp) K := by
  rw [show mask.op.ast = .ITYPE (255,.Regidx 0,.Regidx 10,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c maskPC fieldPC 255 10 0 (by decide)
    (moved s sp).regs).frame (owns (moved s sp).mem)).frameL K

theorem addressFlag (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c field.op.ast fieldPC (field.npc fieldPC)
      onePC (masked s sp) (addressed s sp) K := by
  rw [show field.op.ast = .ITYPE (120,.Regidx 8,.Regidx 11,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c fieldPC onePC 120 11 8 (by decide)
    (masked s sp).regs).frame (owns (masked s sp).mem)).frameL K

theorem setOne (s : State) (sp : PAddr) :
    Retires (GF := GF) cpu c one.op.ast onePC (one.npc onePC)
      lrPC (addressed s sp) (result s sp) K := by
  rw [show one.op.ast = .ITYPE (1,.Regidx 0,.Regidx 12,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c onePC lrPC 1 12 0 (by decide)
    (addressed s sp).regs).frame (owns (addressed s sp).mem)).frameL K

end M0.Runtime.Late.Rcu
