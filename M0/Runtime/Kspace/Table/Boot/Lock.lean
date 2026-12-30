import M0.Runtime.Kspace.Table.Boot.Initialize
import M0.Runtime.Kspace.Table.Boot.Constants

/-! A fresh root frame under an active preemption guard and an acquired
descriptor lock. The loop starts at the first kernel-half PTE on the fresh root. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}

def protectedRows := (Guard.rows ++ Lock.rows) ++ code Enter.setup

structure Held (b : BootConfig) (s t : State) (a sp : PAddr) (x : BitVec 32) : Prop where
  trace : ∃ u v y, Guard.Post s u a x ∧ Lock.Post u v (Claim.flag b a) y ∧
    y &&& 255 = 0 ∧ t = Enter.started v a sp ∧ Enter.Ready v a sp

theorem start [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (frame : Slot.Frame b a)
    (h : Clear.Prepared b.ram s a sp) (layout : Enter.Layout sp)
    (space : Walk.StackSpace s.mem) (gp : s.regs.get 3 = KA.cpuLocal)
    (counter : Word s.mem preemptPA 4 x) (clear : Clear.Isolated s u a)
    {y : BitVec 32} (word : Word s.mem (Claim.flag b a) 4 y) (free : y &&& 255 = 0) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Guard.entry
      iprop(u.own cpu ∗ block a 4096 (fun _ => 0)) protectedRows Enter.loopPC
      iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) ∧ Held b u t a sp x := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨v,first,guard⟩ := Guard.run cpu hc image access (Guard.afterClear clear h.aligned gp counter)
  have writes := (guard.primary ((clear.keep 3 (by decide)).trans gp)).2
  have reading : Word v.mem (Claim.flag b a) 4 y := by
    apply writes.keep
    · rw [clear.mem]; exact word
    apply Or.inl
    rw [Claim.flagPos p frame]
    exact Nat.le_trans (by decide +kernel)
      (Nat.le_trans (frame.afterDataAt p 0 (by decide)) (Nat.le_add_right _ _))
  obtain ⟨w,second,locked⟩ := Lock.runSlot (rsw := rsw) cpu hc image p cov ram frame guard.frame
    reading free
  rw [guard.ra,show jumpPc Guard.returnPC = Enter.entry by decide +kernel] at second
  have ready := Enter.afterLock clear guard locked h.stack layout space
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (Enter.setupRun ready)
  exact ⟨_,((first.append second).append last).frame _,⟨v,w,y,guard,locked,free,rfl,ready⟩⟩

end M0.Runtime.Kspace.Table.Boot
