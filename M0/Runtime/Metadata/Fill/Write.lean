import M0.Runtime.Metadata.Fill.StoreAt

/-! A supervisor SD through a dynamic translation. Opening the target
from the existing memory view and restoring the modified bytes reuses
the same lifting rule as LR/SC. No direct-map lookup is assumed. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris

set_option maxHeartbeats 1700000
set_option maxRecDepth 32768

theorem store [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)
    {s : State} {va pa : PAddr} (dyn : Claim.Dynamic cpu cfg K va pa)
    (pc : PAddr) (row : Row) (rs rt : Reg) (off : BitVec 12) (value : PAddr)
    (addr : s.regs.get rs + off.signExtend 64 = va)
    (val : s.regs.get rt = value) (slot : Has s.mem pa 8)
    (decoded : row.op.ast = .STORE (off,.Regidx rt,.Regidx rs,8) := by rfl)
    (range : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (row.npc pc)
      ((State.mk s.regs (put pa 8 value s.mem)).own cpu) :=
  storeAt cpu hc access .sd (va := va) ⟨dyn.aligned,dyn.ram,dyn.physical,dyn.store⟩
    pc row rs rt off value addr val slot decoded range

end M0.Runtime.Metadata.Fill
