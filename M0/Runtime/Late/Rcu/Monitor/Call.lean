import M0.Runtime.Late.Rcu.Monitor.Link

/-! Follow the successful Once claim into RcuMonitor::new. The large-mask
branch passes the rounded word count to SmallVec::try_grow. -/
namespace M0.Runtime.Late.Rcu.Monitor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {sp : PAddr} {n : BitVec 32}

def tested (s : State) := s.set 14 0
def destination (s : State) := (tested s).set 10 (s.regs.get 2 + 8)
def input (s : State) := (destination s).set 1 resumePC
def vector (t : State) := t.set 10 (t.regs.get 2 + 72)
def args (t : State) := (vector t).set 11 (t.regs.get 9)
def growing (t : State) := (args t).set 1 afterGrowPC
def stop (n : BitVec 32) := if n.toNat ≤ 128 then inlineStartPC else KA.monitorGrow
def tailRows (n : BitVec 32) : Binary.Code := if n.toNat ≤ 128 then [] else growRows
def outState (t : State) (n : BitVec 32) := if n.toNat ≤ 128 then t else growing t
def rows (n : BitVec 32) := callRows ++ (commonRows ++ tailRows n)
def finish (s : State) (sp : PAddr) (n : BitVec 32) := outState (result (input s) sp n) n

theorem capacityAtExit (s : State) (sp : PAddr) (n : BitVec 32) :
    ((finish s sp n).regs.get 9).toNat = (n.toNat + 63) / 64 ∧
    (128 < n.toNat → (finish s sp n).regs.get 11 = words n ∧
      (finish s sp n).regs.get 10 = base sp + 72) := by
  unfold finish outState
  split
  · exact ⟨wordCount n,fun h => by omega⟩
  exact ⟨wordCount n,fun _ => ⟨rfl,rfl⟩⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem maskStep (ok : s.regs.get 13 = 0) :
    Retires (GF := GF) cpu c status.op.ast statusPC (status.npc statusPC)
      branchPC s (tested s) K := by
  have op := execSpecF_andi (GF := GF) cpu (.own 1) c statusPC branchPC 255 14 13 (by decide) s.regs
  rw [ok] at op
  rw [show status.op.ast = .ITYPE (255,.Regidx 13,.Regidx 14,.ANDI) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem testStep (s : State) :
    Retires (GF := GF) cpu c branch.op.ast branchPC (branch.npc branchPC)
      outputPC (tested s) (tested s) K := by
  have op := execSpecF_btype (GF := GF) cpu (.own 1) c branchPC (branch.npc branchPC)
    58 14 0 (by decide) .BEQ (tested s).regs (by decide +kernel)
  rw [show branch.op.ast = .BTYPE (58,.Regidx 0,.Regidx 14,.BEQ) by rfl]
  exact (op.frame (owns s.mem)).frameL K

theorem bufferStep (s : State) :
    Retires (GF := GF) cpu c output.op.ast outputPC (output.npc outputPC)
      callPC (tested s) (destination s) K := by
  rw [show output.op.ast = .ITYPE (8,.Regidx 2,.Regidx 10,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c outputPC callPC 8 10 2 (by decide)
    (tested s).regs).frame (owns s.mem)).frameL K

theorem vecStep (t : State) :
    Retires (GF := GF) cpu c vec.op.ast vecPC (vec.npc vecPC)
      capacityPC t (vector t) K := by
  rw [show vec.op.ast = .ITYPE (72,.Regidx 2,.Regidx 10,.ADDI) by rfl]
  exact ((execSpecF_addi cpu (.own 1) c vecPC capacityPC 72 10 2 (by decide)
    t.regs).frame (owns t.mem)).frameL K

theorem capacityStep (t : State) :
    Retires (GF := GF) cpu c capacity.op.ast capacityPC (capacity.npc capacityPC)
      growCallPC (vector t) (args t) K := by
  have op := execSpecF_add (GF := GF) cpu (.own 1) c capacityPC growCallPC 11 0 9
    (by decide) (vector t).regs
  rw [show (vector t).regs.get 0 = 0#64 by rfl,BitVec.zero_add] at op
  rw [show capacity.op.ast = .RTYPE (.Regidx 9,.Regidx 0,.Regidx 11,.ADD) by rfl]
  exact (op.frame (owns t.mem)).frameL K

variable [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K)
include hc a

theorem enter (ok : s.regs.get 13 = 0) :
    Binary.path phys K cpu c Claim.exitPC (s.own cpu) callRows KA.monitorNew ((input s).own cpu) := by
  unfold callRows
  refine Probe.fetchStep hc a.toAccess (Probe.placed statusPC) (maskStep ok) ?_
  refine Probe.fetchStep hc a.toAccess (Probe.placed branchPC) (testStep s) ?_
  refine Probe.fetchStep hc a.toAccess (Probe.placed outputPC) (bufferStep s) ?_
  exact invoke hc a.toAccess (Probe.placed callPC) (Probe.placed (callPC+4)) (p := call)
    ⟨rfl,rfl,rfl,rfl⟩ (show Call.target call callPC = KA.monitorNew by decide +kernel) (destination s)

theorem exitPath (t : State) (n : BitVec 32) :
    Binary.path phys K cpu c (chosenPC n) (t.own cpu) (tailRows n) (stop n) ((outState t n).own cpu) := by
  unfold chosenPC tailRows stop outState
  split
  · exact Binary.done cpu c _ _
  unfold growRows
  refine Probe.fetchStep hc a.toAccess (Probe.placed vecPC) (vecStep t) ?_
  refine Probe.fetchStep hc a.toAccess (Probe.placed capacityPC) (capacityStep t) ?_
  exact invoke hc a.toAccess (Probe.placed growCallPC) (Probe.placed (growCallPC+4)) (p := grow)
    ⟨rfl,rfl,rfl,rfl⟩ (show Call.target grow growCallPC = KA.monitorGrow by decide +kernel) (args t)

theorem construct (ok : s.regs.get 13 = 0) (h : Ready s sp n) :
    Binary.path phys K cpu c Claim.exitPC (s.own cpu) (rows n) (stop n) ((finish s sp n).own cpu) := by
  have pre : Ready (input s) sp n := ⟨h.stack,h.slots,h.countWord,h.disjoint⟩
  have mid := valid hc a pre
  simp only [Binary.Contract.Valid,contract] at mid
  exact (enter hc a ok).append (mid.append (exitPath hc a _ n))

end M0.Runtime.Late.Rcu.Monitor
