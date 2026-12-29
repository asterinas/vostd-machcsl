import M0.Runtime.Metadata.Claim.Dynamic
import M0.Runtime.AtomicAccess
import M0.Runtime.Allocation.Memory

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
      ((State.mk s.regs (put pa 8 value s.mem)).own cpu) := by
  obtain ⟨old,word⟩ := slot
  have op := execSpecF_sdMapped cpu cfg false KA.rootPPN hc.hok K access.token
    pc (row.npc pc) off rs rt s.regs pa old (by rw [addr]; exact dyn.aligned)
    dyn.ram dyn.physical (by rw [addr]; exact dyn.store)
  rw [val,← decoded] at op
  apply Atomic.Update.liftWord (s := s) (r := s.regs) (write_ok word value)
  exact access.step (i := row) hc op (Binary.done cpu _ _ _) (range.start (by decide))

end M0.Runtime.Metadata.Fill
