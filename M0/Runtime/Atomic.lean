import M0.Runtime.AtomicAmo
import M0.Runtime.AtomicOnce

/-! Read SSTATUS, retain SIE and follow the conditional jump. The
bootstrap configuration fixes SIE, and the masked-out bits need no
concrete values. Both control-flow choices are checked against the ELF. -/

namespace M0.Runtime.Atomic
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped

set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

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
    let r := s.regs
    let a := r.set d (lowerMstatus c.mstatus)
    have read := execSpecF_csrr_sstatus (GF := GF) cpu (DFrac.own 1) c false hc.hok.1
      pc (pc + 4) d hd r
    have check := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c (pc+4) (pc+6)
      2#12 d d hd a
    have choose := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (pc+6) (pc+8)
      imm d 0 hd op (r.set d 0) aligned
    rw [← h0] at read
    rw [← h1, show a.get d = lowerMstatus c.mstatus by
      simp only [a, RegMap.get_ne _ _ hd, RegMap.set_same],
      show BitVec.signExtend 64 2#12 = 2#64 by decide, Rust.sie_clear hc,
      show a.set d 0 = r.set d 0 from RegMap.set_set_same ..] at check
    rw [← h2, RegMap.get_ne _ _ hd, RegMap.set_same, show (r.set d 0).get 0 = 0 by rfl] at choose
    refine stepAt hc ((read.frame (Early.owns s.mem)).frameL _) ?_ (loc.start (by decide)) n0
    refine stepAt hc ((check.frame (Early.owns s.mem)).frameL _) ?_
      (loc.atOffset 4 rfl (by decide)) n1
    exact stepAt hc ((choose.frame (Early.owns s.mem)).frameL _) (done cpu _ _ _)
      (loc.atOffset 6 rfl (by decide)) n2

def cpuStatus : Replay.Piece :=
  statusBranch (KA.ostdInit + 0x98) 10 .BNE 0x1e
    (rv_row% KA.initSnapshot [KA.ostdInit + 0x98])
    (rv_row% KA.initSnapshot [KA.ostdInit + 0x9c])
    (rv_row% KA.initSnapshot [KA.ostdInit + 0x9e])

def logStatus : Replay.Piece :=
  statusBranch FrameMeta.csrPC 9 .BEQ 8
    FrameMeta.csrRows[0].2 FrameMeta.csrRows[1].2 FrameMeta.csrRows[2].2

def pieces : List Replay.Piece := [isa, allocator, logger, earlyAlloc, apOnce, cpuStatus, logStatus, serial]

end M0.Runtime.Atomic
