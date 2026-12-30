import M0.Runtime.Kspace.Table.Unlock.Proof

/-! All three copies of the release sequence share the fence and dynamic
store rule. The selected descriptor supplies the actual translation. -/
namespace M0.Runtime.Kspace.Table.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {b : BootConfig} {s : State} {k : Kind}
    {a va pa : PAddr} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram)
include hc image

theorem run (access : Mapped.Access cpu cfg K) (dyn : Fill.Writable cpu cfg K va pa 1)
    (addr : s.regs.get (reg k) + 4 = va) (byte : Has s.mem pa 1) :
    Binary.path phys K cpu cfg (entry k) (s.own cpu) (rows k) (exitPC k)
      ((released s pa).own cpu) := by
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (fenceRun s k)
  have last := Fill.storeAt (s := s) cpu hc access .sb dyn (entry k+4) (store k) (reg k) 0 4 0
    addr rfl byte (by cases k <;> rfl) (by cases k <;> decide +kernel)
  have npc : (store k).npc (entry k + 4) = exitPC k := by cases k <;> kernel_rfl
  rw [npc] at last
  exact first.append last

theorem runSlot {rsw : Nat → BitVec 2} (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (h : Ready b s a k) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (entry k) (s.own cpu)
      (rows k) (exitPC k) ((released s (flag b a)).own cpu) :=
  run cpu hc image (Tree.access cpu hc b rsw)
    (Slot.field cpu hc p cov ram h.frame (j := 0) (i := 4) (n := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (congrArg (· + 4) h.address) h.byte

theorem valid {rsw : Nat → BitVec 2} (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (h : Ready b s a k) :
    (contract (GF := GF) cpu s (flag b a) k).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (runSlot cpu hc image p cov ram h).consequence .rfl
  iintro H
  iexists released s (flag b a)
  iframe H
  ipureintro
  exact post h.byte

end M0.Runtime.Kspace.Table.Unlock
