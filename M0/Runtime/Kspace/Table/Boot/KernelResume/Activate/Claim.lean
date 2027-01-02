import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Spec

/-! The old SATP remains active while the kernel takes a reference.
Use the live descriptor walk for the AMO, whose source and destination
both name x12. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)
open FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {b : BootConfig} {s t : State} {a n : PAddr} {rsw : Nat → BitVec 2}

def claimed (b : BootConfig) (t : State) (a n : PAddr) : State :=
  ⟨t.regs.set 12 n,put (Slot.pa b a 5) 8 (n+1) t.mem⟩

theorem claim [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (h : Ready b t a n) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg refPC
      (t.own cpu) [(refPC,claimRow)] testPC ((claimed b t a n).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have trans : transSpecA cpu cfg (Tree.token (GF := GF) cpu b rsw)
      (Slot.va a 5) amoswapAq (Slot.pa b a 5) := by
    rw [h.frame.va_eq p cov 5,h.frame.cell_eq p 5 (by decide)]
    exact Tree.translate cpu hc rsw p cov ram (h.frame.pageBound p)
      (Slot.offsetBound b a (by decide)) _ (.inr (.inr (.inr (.inl rfl)))) rfl
  have step := execSpecF_amoMapped cpu cfg false KA.rootPPN hc.hok _
    access.token refPC testPC .AMOADD rfl false 12 12 11 t.regs 8 (.inr rfl)
    (Slot.pa b a 5) n (by rw [h.ref]; exact h.frame.vaAligned 5)
    (h.frame.inRam p ram 5 (by decide)) (h.frame.paAligned p 5 (by decide))
    (by rw [h.ref]; exact trans)
  rw [h.inc,show umoNew .AMOADD (BitVec.setWidth (8*8) (1 : PAddr)) n = n+1 from
    BitVec.add_comm 1 n,show BitVec.signExtend 64 n = n by simp,ite_eq_right (by decide)] at step
  apply M0.Runtime.Atomic.Update.liftWord (write_ok h.count (n+1))
  exact access.step (i := claimRow) hc step (Binary.done cpu _ _ _)
    ((show CodeRange refPC 4 by decide +kernel).start (by decide))


end M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
