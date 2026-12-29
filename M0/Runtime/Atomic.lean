import M0.Runtime.AtomicAmo
import M0.Runtime.AtomicOnce

/-! Read SSTATUS, retain SIE and follow the conditional jump. The
bootstrap configuration fixes SIE, and the masked-out bits need no
concrete values. Both control-flow choices are checked against the ELF. -/

namespace M0.Runtime.Atomic
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

/-- Save SSTATUS in one register and the masked SIE bit in a possibly
different register. The second instruction may be compressed or full size. -/
theorem statusMaskWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {c : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) c) (access : Access cpu c K) (s : Early.State)
    (pc finishPC : Addr) (src dst : Reg) (load mask : Row)
    (hs : src ≠ 0 := by decide) (hd : dst ≠ 0 := by decide)
    (loc : CodeRange pc 8 := by decide +kernel)
    (h0 : load.op.ast = .CSRReg (0x100#12, .Regidx 0#5, .Regidx src, .CSRRS) := by rfl)
    (h1 : mask.op.ast = .ITYPE (2#12, .Regidx src, .Regidx dst, .ANDI) := by rfl)
    (n0 : load.npc pc = pc + 4 := by decide +kernel)
    (n1 : mask.npc (pc+4) = finishPC := by decide +kernel) :
    Binary.path phys K cpu c pc (s.own cpu) [(pc,load),(pc + 4,mask)] finishPC
      (((s.set src (lowerMstatus c.mstatus)).set dst 0).own cpu) := by
  let r := s.regs
  let a := r.set src (lowerMstatus c.mstatus)
  have read := execSpecF_csrr_sstatus (GF := GF) cpu (DFrac.own 1) c false hc.hok.1
    pc (pc + 4) src hs r
  have check := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c (pc+4) finishPC
    2#12 dst src hd a
  rw [← h0] at read
  rw [← h1, show a.get src = lowerMstatus c.mstatus by
    simp only [a, RegMap.get_ne _ _ hs, RegMap.set_same],
    show BitVec.signExtend 64 2#12 = 2#64 by decide, Rust.sie_clear hc] at check
  refine access.step (pc' := pc+4) (P' := iprop(gprFile cpu a ∗ Early.owns s.mem))
    hc ?_ ?_ (loc.start (by decide))
  · rw [n0]
    exact (read.frame (Early.owns s.mem)).frameL _
  refine access.step hc ?_ (Binary.done cpu _ _ _) (loc.atOffset 4 rfl (by decide))
  rw [n1]
  exact (check.frame (Early.owns s.mem)).frameL _

/-- Read SSTATUS and branch on the masked SIE bit, retaining the
caller's translation resource across all three instructions. -/
theorem statusBranchWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {c : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) c) (access : Access cpu c K) (s : Early.State)
    (pc : Addr) (d : Reg) (op : bop) (imm : BitVec 13)
    (load mask branch : Row)
    (hd : d ≠ 0 := by decide)
    (loc : CodeRange pc 10 := by decide +kernel)
    (h0 : load.op.ast = .CSRReg (0x100#12, .Regidx 0#5, .Regidx d, .CSRRS) := by rfl)
    (h1 : mask.op.ast = .ITYPE (2#12, .Regidx d, .Regidx d, .ANDI) := by rfl)
    (h2 : branch.op.ast = .BTYPE (imm, .Regidx 0, .Regidx d, op) := by rfl)
    (n0 : load.npc pc = pc + 4 := by decide +kernel)
    (n1 : mask.npc (pc+4) = pc + 6 := by decide +kernel)
    (n2 : branch.npc (pc+6) = pc + 8 := by decide +kernel)
    (aligned : (pc + 6 + BitVec.signExtend 64 imm).toNat % 2 = 0 := by decide +kernel) :
    Binary.path phys K cpu c pc (s.own cpu) [(pc,load),(pc + 4,mask),(pc + 6,branch)]
      (if bcond op 0 0 then pc + 6 + BitVec.signExtend 64 imm else pc + 8)
      ((s.set d 0).own cpu) := by
  let r := s.regs
  have head := statusMaskWith cpu hc access s pc (pc+6) d d load mask hd hd
    ⟨loc.aligned,loc.lower,Nat.le_trans (Nat.add_le_add_left (by decide) _) loc.upper⟩ h0 h1 n0 n1
  have same : (s.set d (lowerMstatus c.mstatus)).set d 0 = s.set d 0 := by
    simp only [Early.State.set,RegMap.set_set_same]
  rw [same] at head
  have choose := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (pc+6) (pc+8)
    imm d 0 hd op (r.set d 0) aligned
  rw [← h2, RegMap.get_ne _ _ hd, RegMap.set_same, show (r.set d 0).get 0 = 0 by rfl] at choose
  refine head.append (ys := [(pc+6,branch)]) ?_
  refine access.step hc ?_ (Binary.done cpu _ _ _) (loc.atOffset 6 rfl (by decide))
  rw [n2]
  exact (choose.frame (Early.owns s.mem)).frameL _

private def statusBranch (pc : Addr) (d : Reg) (op : bop) (imm : BitVec 13)
    (load mask branch : Row)
    (hd : d ≠ 0 := by decide)
    (loc : CodeRange pc 10 := by decide +kernel)
    (h0 : load.op.ast = .CSRReg (0x100#12, .Regidx 0#5, .Regidx d, .CSRRS) := by rfl)
    (h1 : mask.op.ast = .ITYPE (2#12, .Regidx d, .Regidx d, .ANDI) := by rfl)
    (h2 : branch.op.ast = .BTYPE (imm, .Regidx 0, .Regidx d, op) := by rfl)
    (n0 : load.npc pc = pc + 4 := by decide +kernel)
    (n1 : mask.npc (pc+4) = pc + 6 := by decide +kernel)
    (n2 : branch.npc (pc+6) = pc + 8 := by decide +kernel)
    (aligned : (pc + 6 + BitVec.signExtend 64 imm).toNat % 2 = 0 := by decide +kernel) :
    Replay.Piece where
  pc := pc
  rows := [(pc,load),(pc + 4,mask),(pc + 6,branch)]
  run _ s := some (if bcond op 0 0 then pc + 6 + BitVec.signExtend 64 imm else pc + 8,
    s.set d 0)
  sound := by
    intro platform win hlc GF gs ctx cpu c hc bank within s pf t h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact statusBranchWith cpu hc (Access.boot cpu hc) s pc d op imm load mask branch
      hd loc h0 h1 h2 n0 n1 n2 aligned

def cpuStatus : Replay.Piece :=
  statusBranch (rv_pc% KA.ostdInit [40]) 10 .BNE 0x1e
    (rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [40])])
    (rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [41])])
    (rv_row% KA.initSnapshot [(rv_pc% KA.ostdInit [42])])

def logStatus : Replay.Piece :=
  statusBranch FrameMeta.csrPC 9 .BEQ 8
    FrameMeta.csrRows[0].2 FrameMeta.csrRows[1].2 FrameMeta.csrRows[2].2

def pieces : List Replay.Piece := [isa, allocator, logger, earlyAlloc, apOnce, cpuStatus, logStatus, serial, commandOnce]

end M0.Runtime.Atomic
