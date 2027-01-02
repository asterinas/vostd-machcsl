import M0.Runtime.Late.Probe.Spec

/-! Execute a signed byte probe with an arbitrary installed root, caller
state and status. The acquire fence also runs on the slow path. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

variable {p : Site} {s : State} {v : BitVec 8}

theorem Ready.result (h : Ready p s v) :
    (p.result s v).regs.get 10 = v.signExtend 64 ∧
    (p.result s v).regs.get 8 = 2 ∧ (p.result s v).mem = s.mem := by
  unfold Site.result
  split
  · exact ⟨rfl,rfl,rfl⟩
  rename_i e
  exact ⟨rfl,h.reuse (by cases eq : p.literal <;> simp_all),rfl⟩

private theorem compare (v : BitVec 8) :
    bcond .BNE (v.signExtend 64) 2 = decide (v ≠ 2) := by
  revert v
  decide +kernel

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem high (l : Linked p) (s : State) :
    Retires (GF := GF) cpu c p.high.op.ast p.pc (p.high.npc p.pc) p.loPC s (p.upper s) K := by
  rw [l.high]
  exact ((execSpecF_auipc cpu (.own 1) c p.pc p.loPC (PcRel.hi20 p.pc p.flag) 10
    (by decide) s.regs).frame (owns s.mem)).frameL K

theorem load [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (l : Linked p) (h : Ready p s v) :
    Retires (GF := GF) cpu c p.load.op.ast p.loPC (p.load.npc p.loPC)
      p.afterLoad (p.upper s) (p.loaded s v) K := by
  have eq : (p.upper s).regs.get 10 + (PcRel.lo12 p.pc p.flag).signExtend 64 = p.flag := l.addr
  have op := execSpecF_lbMapped cpu c false root hc.hok K a.token p.loPC p.afterLoad
    (PcRel.lo12 p.pc p.flag) 10 10 (by decide) (p.upper s).regs (phys p.flag) (.own 1) v
    (BootWindow.ram l.ram) (by rw [eq]; exact a.read _ l.data)
  have mem := Early.access_own (GF := GF) (m := s.mem) (m' := s.mem)
    (a := phys p.flag) (n := 1) (w := v) (v := none) h.flag
  rw [l.load]
  exact op.memAccess mem

theorem literal (l : Linked p) {i : Binary.Row} (e : p.literal = some i) (s : State) (v : BitVec 8) :
    Retires (GF := GF) cpu c i.op.ast p.afterLoad (i.npc p.afterLoad)
      p.fencePC (p.loaded s v) (p.result s v) K := by
  rw [l.literal i e]
  simp only [Site.fencePC,Site.result,e,Option.isSome_some,ite_true]
  exact ((execSpecF_addi cpu (.own 1) c p.afterLoad (i.npc p.afterLoad) 2 8 0 (by decide)
    (p.loaded s v).regs).frame (owns s.mem)).frameL K

theorem barrier (hc : KernelResume.Switch.Configured (GF := GF) c root) (l : Linked p) (s : State) :
    Retires (GF := GF) cpu c p.fence.op.ast p.fencePC (p.fence.npc p.fencePC)
      p.testPC s s K := by
  rw [l.fence]
  exact ((execSpecF_fence_r_rw cpu (.own 1) c false hc.hok.1 hc.he p.fencePC p.testPC
    0 0 s.regs).frame (owns s.mem)).frameL K

theorem branch (l : Linked p) (h : Ready p s v) :
    Retires (GF := GF) cpu c p.test.op.ast p.testPC (p.test.npc p.testPC)
      (p.exitPC v) (p.result s v) (p.result s v) K := by
  have op := execSpecF_btype (GF := GF) cpu (.own 1) c p.testPC p.fallthrough p.displacement
    10 8 (by decide) .BNE (p.result s v).regs (by rw [l.target]; exact l.even)
  rw [h.result.1,h.result.2.1,compare,l.target] at op
  simp only [decide_eq_true_eq,ne_eq,ite_not] at op
  rw [l.test]
  exact (op.frame (owns (p.result s v).mem)).frameL K

end M0.Runtime.Late.Probe
