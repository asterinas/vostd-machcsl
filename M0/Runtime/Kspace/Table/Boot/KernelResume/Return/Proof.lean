import M0.Runtime.Kspace.Table.Boot.KernelResume.Return.Spec

/-! The compressed instructions restore only ra and sp. The stack
word stays owned and the return obeys the JALR low-bit rule. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Return
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (finishPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {cpu : CPU} {K : IProp GF} {sp link : PAddr} {s : State}
    {root : BitVec 44}

theorem read (hc : Switch.Configured (GF := GF) cfg root) (image : imageBank.Within machine.ram)
    (access : Access cpu cfg K sp) (h : Ready s sp link) :
    Retires (GF := GF) cpu cfg readRow.op.ast finishPC (readRow.npc finishPC)
      adjustPC s (s.set 1 link) K := by
  have addr : s.regs.get 2 + BitVec.signExtend 64 (40 : BitVec 12) = slot sp := by rw [h.stack]; rfl
  have legal := h.saved.1
  simp only [Early.legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at legal
  obtain ⟨⟨⟨_,al⟩,pa⟩,ram⟩ := legal
  have op := execSpecF_ldMapped cpu cfg false root hc.hok K access.token
    finishPC adjustPC 40 1 2 (by decide) s.regs (physical (slot sp)) (.own 1) link
    (by rw [addr]; exact al) (image.contains ram) pa (by rw [addr]; exact access.read)
  rw [show readRow.op.ast = .LOAD (40,.Regidx 2,.Regidx 1,false,8) by rfl,
    show readRow.npc finishPC = adjustPC by rfl]
  have own := Early.access_own (GF := GF) (m := s.mem) (m' := s.mem)
    (a := physical (slot sp)) (n := 8) (w := link) (v := none) h.saved.2
  have done := op.memAccess own
  exact done

omit [BootWindow] in
theorem adjust (h : Ready s sp link) :
    Retires (GF := GF) cpu cfg adjustRow.op.ast adjustPC (adjustRow.npc adjustPC)
      retPC (s.set 1 link) (restored s sp link) K := by
  have op := execSpecF_addi (GF := GF) cpu (.own 1) cfg adjustPC retPC 48 2 2 (by decide)
    (s.set 1 link).regs
  have back : (s.set 1 link).regs.get 2 + BitVec.signExtend 64 (48 : BitVec 12) = sp := by
    change s.regs.get 2 + 48 = sp
    rw [h.stack,frame,BitVec.add_assoc]
    exact BitVec.add_zero sp
  rw [back] at op
  rw [show adjustRow.op.ast = .ITYPE (48,.Regidx 2,.Regidx 2,.ADDI) by rfl,
    show adjustRow.npc adjustPC = retPC by rfl]
  exact (op.frame (Early.owns s.mem)).frameL K

omit [BootWindow] in
theorem jump (hc : Switch.Configured (GF := GF) cfg root) (s : State) (sp link : PAddr) :
    Retires (GF := GF) cpu cfg retRow.op.ast retPC (retRow.npc retPC)
      (jumpPc link) (restored s sp link) (restored s sp link) K := by
  have op := execSpecF_ret cpu (.own 1) cfg false hc.hok.1 retPC (retRow.npc retPC)
    1 (restored s sp link).regs
  rw [show (restored s sp link).regs.get 1 = link by rfl] at op
  rw [show retRow.op.ast = .JALR (0,.Regidx 1,.Regidx 0) by rfl]
  exact (op.frame (Early.owns s.mem)).frameL K

end M0.Runtime.Kspace.Table.Boot.KernelResume.Return
