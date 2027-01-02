import M0.Runtime.Late.Probe.Proof

/-! The same path covers the four-instruction and five-instruction
sequences. No assumption is made about the value of the status byte. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Access cpu c K)
    {p : Site} {s : State} {v : BitVec 8}

include hc a

theorem fetchStep {pc mid dst : PAddr} {i : Binary.Row} {tail : Binary.Code}
    {t z : State} (f : Fetch pc)
    (ins : Retires cpu c i.op.ast pc (i.npc pc) mid s t K)
    (rest : Binary.path phys K cpu c mid (t.own cpu) tail dst (z.own cpu)) :
    Binary.path phys K cpu c pc (s.own cpu) ((pc,i) :: tail) dst (z.own cpu) :=
  Binary.step hc.hok.1 hc.hmie hc.he (BootWindow.ram f.ram) f.aligned f.offset
    (a.fetch _ f.lo) (by rw [← f.linear]; exact a.fetch _ f.hi) ins rest

theorem valid (l : Linked p) (h : Ready p s v) :
    (contract (GF := GF) p cpu s v).Valid phys K cpu c := by
  unfold Binary.Contract.Valid
  dsimp only [contract,Site.rows]
  refine fetchStep hc a l.first (high l s) ?_
  refine fetchStep hc a l.second (load hc a l h) ?_
  have tail : Binary.path phys K cpu c p.fencePC ((p.result s v).own cpu) p.suffix
      (p.exitPC v) ((p.result s v).own cpu) := by
    unfold Site.suffix
    refine fetchStep hc a l.barrier (barrier hc l _) ?_
    exact fetchStep hc a l.branch (branch l h) (Binary.done cpu c _ _)
  cases e : p.literal with
  | some i =>
    exact fetchStep hc a (l.third (by rw [e]; rfl)) (literal l e s v) tail
  | none =>
    have eq : p.fencePC = p.afterLoad := by rw [Site.fencePC,e]
    have state : p.result s v = p.loaded s v := by simp [Site.result,e]
    rw [eq,state] at tail
    rw [state]
    exact tail

end M0.Runtime.Late.Probe
