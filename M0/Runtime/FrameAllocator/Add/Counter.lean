import M0.Runtime.FrameAllocator.Add.Spec
import MachCSL.WpMappedMemAmo

/-! AMOADD.D targets x0. Its write increases the byte counter using
64-bit modular arithmetic. The old value is deliberately discarded. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped Allocation Iris Iris.BI
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1750000

def counted (s : State) (bytes old : PAddr) : State :=
  ⟨s.regs,put Feed.counter 8 (bytes+old) s.mem⟩

theorem count [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    {s : State} {bytes old : PAddr} (ptr : s.regs.get 10 = counterVA)
    (size : s.regs.get 8 = bytes) (word : Word s.mem Feed.counter 8 old) :
    Binary.path phys K cpu cfg amoPC (s.own cpu) [(amoPC,amoRow)] exitPC
      ((counted s bytes old).own cpu) := by
  have amo := execSpecF_amoMapped cpu cfg false KA.rootPPN hc.hok K access.token
    amoPC (amoRow.npc amoPC) .AMOADD rfl false 0 10 8 s.regs 8 (.inr rfl) Feed.counter old
    (by rw [ptr]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ptr]; exact access.high _ _ _ (.inr (.inr (.inr (.inl rfl)))) (by decide +kernel))
  rw [size] at amo
  apply M0.Runtime.Atomic.Update.liftWord (write_ok word (bytes+old))
  exact access.step (i := amoRow) hc amo (Binary.done cpu _ _ _)
    ((show CodeRange amoPC 4 by decide +kernel).start (by decide))

end M0.Runtime.FrameAllocator.Add
