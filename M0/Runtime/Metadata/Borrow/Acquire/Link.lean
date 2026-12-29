import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Acquire.Proof

/-! Lift the AMO step through the owned span, then compose its path
with the SSTATUS check and the reads of the dismissal byte and option. -/
namespace M0.Runtime.Metadata.Borrow.Acquire
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {s : State} {cfg : MConf}

theorem amoValid (cpu : CPU) (hc : Config (GF := GF) cfg) :
    acquire.valid (GF := GF) cpu cfg := by
  intro r accept
  change (r.get 10 == table+8 && r.get 11 == 1) = true at accept
  simp only [Bool.and_eq_true,beq_iff_eq] at accept
  have hop : amoRow.op.ast =
      .AMO (.AMOOR,true,false,.Regidx 11,.Regidx 10,4,.Regidx 12) := by rfl
  have amo := execSpecF_amoor_w_aqMapped cpu cfg false KA.rootPPN hc.hok (T cpu) (token cpu)
    amoPC (amoRow.npc amoPC) 12 10 11 (by decide) r lockPA 0
    (by rw [accept.1]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [accept.1]; exact translate cpu hc _ _ _ (.inr (.inr (.inr (.inl rfl)))))
  rw [accept.2,← hop] at amo
  exact step (i := amoRow) hc amo (done cpu _ _ _)

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready s) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg := by
  let m := put lockPA 4 1 s.mem
  let r := ((prepared s.regs).set 12 0).set 12 0
  have start := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ (prepare s)
  have lock := Atomic.Update.lift (amoValid cpu hc) (acquireRun h)
  have branch := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ (acquired s.regs m)
  have csr : status.run imageBank ⟨r,m⟩ = some ((rv_next% checkPC [3]),⟨checked s.regs,m⟩) := by rfl
  have sie := status.sound cpu hc bank csr
  have last := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ (inspectRun h)
  have path := (((start.append lock).append branch).append sie).append last
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists State.mk (result s.regs) m
  iframe H
  ipureintro
  exact postOf h

theorem fromGuard (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (gp : bootGP s.regs)
    (lock : Report.Word s.mem (KA.highPA KA.bootTable) 4 0) (dismiss : Report.Word s.mem (KA.highPA KA.bootDismissed) 1 0)
    (empty : Report.Word s.mem (KA.highPA KA.bootTable + 8) 8 0) :
    path (GF := GF) cpu cfg guardReturn (s.own cpu) rows initPC
      iprop(∃ t : State, ⌜Post s t⌝ ∗ t.own cpu) := by
  have addr : dismissed s.regs = KA.bootDismissed := by
    rw [dismissed,show s.regs.get 3 = KA.cpuLocal from gp]
    decide +kernel
  refine valid cpu hc bank ⟨lock,?_,?_,?_,empty⟩
  · rw [addr]
    decide +kernel
  · rw [addr]
    exact dismiss
  rw [addr]
  decide +kernel

end M0.Runtime.Metadata.Borrow.Acquire
