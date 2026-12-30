import M0.Runtime.FrameAllocator.ListId.Spec
import M0.Runtime.AtomicAccess
import MachCSL.WpMappedMemAmo

/-! The same shared ID counter is incremented by the initial feed,
the split loop and later rebalancing. The source and destination
registers may coincide. The caller checks the returned old value. -/
namespace M0.Runtime.FrameAllocator.ListId
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata
open Report (Word)
open Iris Iris.BI

theorem incrementAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (pc : PAddr) (row : Row) (rd rs rt : Reg) {s : State} {id : PAddr}
    (ptr : s.regs.get rs = address) (one : s.regs.get rt = 1)
    (word : Word s.mem counter 8 id)
    (op : row.op.ast = .AMO (.AMOADD,false,false,.Regidx rt,.Regidx rs,(8 : Nat),.Regidx rd) := by rfl)
    (loc : CodeRange pc 4 := by decide +kernel) (nz : rd ≠ 0#5 := by decide) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (row.npc pc)
      ((State.mk (s.regs.set rd id) (put counter 8 (id+1) s.mem)).own cpu) := by
  have step := execSpecF_amoMapped cpu cfg false KA.rootPPN hc.hok K access.token
    pc (row.npc pc) .AMOADD rfl false rd rs rt s.regs 8 (.inr rfl) counter id
    (by rw [ptr]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ptr]; exact access.high _ _ _ (.inr (.inr (.inr (.inl rfl)))) (by decide +kernel))
  rw [one,← op,show umoNew .AMOADD (BitVec.setWidth (8*8) (1 : PAddr)) id = id+1 from
    BitVec.add_comm 1 id] at step
  apply M0.Runtime.Atomic.Update.liftWord (write_ok word (id+1))
  refine access.step (i := row) hc ?_ (Binary.done cpu _ _ _) (loc.start (by decide))
  rw [show BitVec.signExtend 64 id = id by simp,ite_eq_right nz] at step
  exact step

end M0.Runtime.FrameAllocator.ListId
