import MachCSL.WpSmodeDivRem
import M0.Runtime.Early.EarlyCheck

/-! Link a checked DIVU row to the supervisor instruction rule without
restricting the translation token or the chosen register assignment. -/
namespace M0.Early
open MachCSL LeanRV64D M0.Mapped M0.Bare Iris

theorem divuAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (pc : PAddr) (d rs rt : Reg) (row : Row) {s : State} {v : PAddr}
    (nz : s.regs.get rt ≠ 0) (eq : s.regs.get rs / s.regs.get rt = v)
    (op : row.op.ast = .DIV (.Regidx rt, .Regidx rs, .Regidx d, true) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (hd : d ≠ 0 := by decide)
    (nextPC : row.npc pc = pc + 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (pc+4) ((s.set d v).own cpu) := by
  have move := execSpecF_divu (GF := GF) cpu (DFrac.own 1) cfg pc (pc+4) d rs rt hd s.regs nz
  rw [← op,eq] at move
  refine access.step hc ?_ (Binary.done cpu _ _ _) (loc.start (by decide))
  rw [nextPC]
  exact (move.frame (Early.owns s.mem)).frameL _

end M0.Early
