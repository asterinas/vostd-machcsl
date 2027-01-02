import M0.Runtime.Late.Probe.Link
import M0.Layout.AddressPair
import M0.Boot.Call

/-! The linker pairs used at bootstrap work with the installed page
table too. Reuse the original encoding and relocation checks. Fetch
both halfwords of each instruction using the current invariant. -/
namespace M0.Runtime.Late
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 800000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Probe.Access cpu c K)
    {pc dest : PAddr} (first : Probe.Fetch pc) (second : Probe.Fetch (pc+4))

include hc a first second

theorem materialize {p : AddressPair.Pair} {d : Binary.Reg}
    (hv : AddressPair.Valid p d) (target : AddressPair.target p pc = dest) (s : State) :
    Binary.path phys K cpu c pc (s.own cpu) (AddressPair.rows p pc) (pc+8)
      ((s.set d dest).own cpu) := by
  let t := s.set d (AddressPair.intermediate p pc)
  have hi := execSpecF_auipc (GF := GF) cpu (.own 1) c pc (pc+4) (AddressPair.upper p) d hv.nz s.regs
  have lo := execSpecF_addi (GF := GF) cpu (.own 1) c (pc+4) (pc+8)
    (AddressPair.lower p) d d hv.nz t.regs
  have get : t.regs.get d = AddressPair.intermediate p pc := by
    change (s.regs.set d _).get d = _
    rw [RegMap.get_ne _ _ hv.nz,RegMap.set_same]
  unfold AddressPair.target at target
  rw [get,target,show t.regs.set d dest = s.regs.set d dest from RegMap.set_set_same ..] at lo
  unfold AddressPair.rows
  refine Probe.fetchStep hc a (t := t) (mid := pc+4) first ?_ ?_
  · rw [hv.highOp,Binary.Row.npc,hv.highLen]
    exact (hi.frame (owns s.mem)).frameL K
  refine Probe.fetchStep hc a (t := s.set d dest) (mid := pc+8) second ?_ (Binary.done cpu c _ _)
  rw [hv.lowOp,Binary.Row.npc,hv.lowLen,BitVec.add_assoc]
  exact (lo.frame (owns s.mem)).frameL K

theorem invoke {p : Call.Pair} (hv : Call.Valid p) (target : Call.target p pc = dest) (s : State) :
    Binary.path phys K cpu c pc (s.own cpu) (Call.rows p pc) dest ((s.set 1 (pc+8)).own cpu) := by
  let t := s.set 1 (Call.intermediate p pc)
  have hi := execSpecF_auipc (GF := GF) cpu (.own 1) c pc (pc+4) (Call.upper p) 1 (by decide) s.regs
  have lo := execSpecF_jalrImm (GF := GF) cpu (.own 1) c false hc.hok.1 (pc+4) (pc+8)
    (Call.lower p) 1 1 (by decide) t.regs
  unfold Call.target at target
  rw [show t.regs.get 1 = Call.intermediate p pc by rfl,target,
    show t.regs.set 1 (pc+8) = s.regs.set 1 (pc+8) from RegMap.set_set_same ..] at lo
  unfold Call.rows
  refine Probe.fetchStep hc a (t := t) (mid := pc+4) first ?_ ?_
  · rw [hv.highOp,Binary.Row.npc,hv.highLen]
    exact (hi.frame (owns s.mem)).frameL K
  refine Probe.fetchStep hc a (t := s.set 1 (pc+8)) (mid := dest) second ?_ (Binary.done cpu c _ _)
  rw [hv.lowOp,Binary.Row.npc,hv.lowLen,BitVec.add_assoc]
  exact (lo.frame (owns s.mem)).frameL K

end M0.Runtime.Late
