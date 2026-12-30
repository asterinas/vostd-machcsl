import M0.Runtime.FrameAllocator.Add.Spec
import MachCSL.WpMappedMemAmo

/-! AMOADD.D targeting x0. Both free-memory registration and allocation
update the same CPU-local word with a signed byte delta, modulo 2^64. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped Allocation Iris Iris.BI
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1750000

def counted (s : State) (bytes old : PAddr) : State :=
  ⟨s.regs,put Feed.counter 8 (bytes+old) s.mem⟩

theorem countAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (pc : PAddr) (row : Row) (rs rt : Reg) {s : State} {bytes old : PAddr}
    (ptr : s.regs.get rs = counterVA)
    (size : s.regs.get rt = bytes) (word : Word s.mem Feed.counter 8 old)
    (op : row.op.ast = .AMO (.AMOADD,false,false,.Regidx rt,.Regidx rs,(8 : Nat),.Regidx 0) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (row.npc pc)
      ((counted s bytes old).own cpu) := by
  have amo := execSpecF_amoMapped cpu cfg false KA.rootPPN hc.hok K access.token
    pc (row.npc pc) .AMOADD rfl false 0 rs rt s.regs 8 (.inr rfl) Feed.counter old
    (by rw [ptr]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ptr]; exact access.high _ _ _ (.inr (.inr (.inr (.inl rfl)))) (by decide +kernel))
  rw [size,← op] at amo
  apply M0.Runtime.Atomic.Update.liftWord (write_ok word (bytes+old))
  exact access.step (i := row) hc amo (Binary.done cpu _ _ _)
    (loc.start (by decide))

end M0.Runtime.FrameAllocator.Add
