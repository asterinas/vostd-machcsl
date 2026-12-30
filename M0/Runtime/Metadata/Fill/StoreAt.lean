import M0.Runtime.Metadata.Claim.Dynamic
import M0.Runtime.AtomicAccess
import M0.Runtime.Allocation.Memory

/-! A sized store through a translated data address. Its width
determines both the alignment checks and the exact ownership required. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris Iris.BI

set_option maxHeartbeats 1900000
set_option maxRecDepth 32768

structure Writable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (cfg : MConf) (K : IProp GF) (va pa : PAddr) (n : Nat) : Prop where
  aligned : va.toNat % n = 0
  ram : inRam pa n
  physical : pa.toNat % n = 0
  store : transSpecA cpu cfg K va (.Store .Data) pa

theorem storeAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)
    {s : State} {va pa : PAddr} (op : Store) (dyn : Writable cpu cfg K va pa op.width)
    (pc : PAddr) (row : Row) (rs rt : Reg) (off : BitVec 12) (value : BitVec (8*op.width))
    (addr : s.regs.get rs + off.signExtend 64 = va)
    (val : op.value (s.regs.get rt) = value) (slot : Has s.mem pa op.width)
    (decoded : row.op.ast = op.ast rs rt off := by rfl)
    (range : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys K cpu cfg pc (s.own cpu) [(pc,row)] (row.npc pc)
      ((State.mk s.regs (put pa op.width value s.mem)).own cpu) := by
  obtain ⟨old,word⟩ := slot
  have rule : execSpecPP cpu (DFrac.own 1) .Supervisor cfg .Supervisor cfg
      (op.ast rs rt off) pc (row.npc pc) (row.npc pc)
      iprop(K ∗ gprFile cpu s.regs ∗ bytesPointsTo pa op.width (DFrac.own 1) old)
      iprop(K ∗ gprFile cpu s.regs ∗ bytesPointsTo pa op.width (DFrac.own 1) (op.value (s.regs.get rt))) := by
    have al := addr.symm ▸ dyn.aligned
    have tr := dyn.store
    rw [← addr] at tr
    cases op with
    | sb =>
      exact execSpecF_sbMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rs rt s.regs pa old dyn.ram tr
    | sh =>
      exact execSpecF_shMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rs rt s.regs pa old al dyn.ram dyn.physical tr
    | sw =>
      exact execSpecF_swMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rs rt s.regs pa old al dyn.ram dyn.physical tr
    | sd =>
      exact execSpecF_sdMapped cpu cfg false KA.rootPPN hc.hok K access.token
        pc _ off rs rt s.regs pa old al dyn.ram dyn.physical tr
  rw [val,← decoded] at rule
  apply Atomic.Update.liftWord (s := s) (r := s.regs) (write_ok word value)
  exact access.step (i := row) hc rule (Binary.done cpu _ _ _) (range.start (by decide))

end M0.Runtime.Metadata.Fill
