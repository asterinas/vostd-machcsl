import M0.Runtime.Metadata.Fill.StoreAt

/-! A load using an explicit translation, including signed and
unsigned subword loads. A read permission suffices. Callers can
supply a descriptor mapping or another translated address. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris
open Report (Word)

set_option maxHeartbeats 1700000
set_option maxRecDepth 32768

theorem loadAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)
    {s : State} {va pa : PAddr} (op : Load) (pc : PAddr) (row : Row)
    (rs rd : Reg) (off : BitVec 12) {v : BitVec (8*op.width)}
    (addr : s.regs.get rs + off.signExtend 64 = va)
    (aligned : va.toNat % op.width = 0) (ram : inRam pa op.width)
    (physical : pa.toNat % op.width = 0)
    (read : transSpecA cpu cfg K va (.Load .Data) pa)
    (word : Word s.mem pa op.width v) (nz : rd ≠ 0 := by decide)
    (decoded : row.op.ast = op.ast rd rs off := by rfl)
    (range : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (row.npc pc)
      ((s.set rd (op.extend v)).own cpu) := by
  have rule : Retires cpu cfg (op.ast rd rs off) pc (row.npc pc) (row.npc pc)
      s (s.set rd (op.extend v)) K := by
    rw [← addr] at aligned read
    have own := Early.access_own (GF := GF) word
    cases op with
    | lb =>
      exact (execSpecF_lbMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v ram read).memAccess own
    | lbu =>
      exact (execSpecF_lbuMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v ram read).memAccess own
    | lh =>
      exact (execSpecF_lhMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v aligned ram physical read).memAccess own
    | lhu =>
      exact (execSpecF_lhuMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v aligned ram physical read).memAccess own
    | lw =>
      exact (execSpecF_lwMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v aligned ram physical read).memAccess own
    | lwu =>
      exact (execSpecF_lwuMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v aligned ram physical read).memAccess own
    | ld =>
      exact (execSpecF_ldMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rd rs nz s.regs pa (.own 1) v aligned ram physical read).memAccess own
  rw [← decoded] at rule
  exact access.step (i := row) hc rule (Binary.done cpu _ _ _) (range.start (by decide))

end M0.Runtime.Metadata.Fill
