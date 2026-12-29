import M0.Runtime.Metadata.Fill.Write

/-! Pair the descriptor SD rule with a read that keeps both the
translation resource and every byte of the descriptor. -/
namespace M0.Runtime.FrameAllocator.Enlist
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Metadata Iris

theorem load [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)
    {s : State} {va pa : PAddr} (dyn : Claim.Dynamic cpu cfg K va pa)
    (pc : PAddr) (row : Row) (rs rd : Reg) (off : BitVec 12) (value : PAddr)
    (addr : s.regs.get rs + off.signExtend 64 = va) (word : Report.Word s.mem pa 8 value)
    (decoded : row.op.ast = .LOAD (off,.Regidx rs,.Regidx rd,false,8) := by rfl)
    (nz : rd ≠ 0 := by decide) (range : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (row.npc pc)
      ((s.set rd value).own cpu) := by
  have op := execSpecF_ldMapped cpu cfg false KA.rootPPN hc.hok K access.token
    pc (row.npc pc) off rd rs nz s.regs pa (.own 1) value (by rw [addr]; exact dyn.aligned)
    dyn.ram dyn.physical (by rw [addr]; exact dyn.load)
  rw [← decoded] at op
  have own := Early.access_own (GF := GF) word
  exact access.step (i := row) hc (op.memAccess own) (Binary.done cpu _ _ _)
    (range.start (by decide))

end M0.Runtime.FrameAllocator.Enlist
