import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Result

/-! Release the kernel guard through the level-one branch, then execute all
four conditional unlock checks in init_kernel_page_table. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)
open DirectMap
open Linear Linear.Fill

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u : State} {a word : PAddr} {img : Image} {inv : Cached.Inventory}

theorem checkRun {v w : State} (p : Plan b) (drop : Dropped t v inv) (back : Back b v w inv) :
    Early.run dropReturnPC w KernelStart.checks imageBank = some (nextPC,Empty.checked w) :=
  Empty.executeAt (pc := dropReturnPC) (backEmpty p drop back) (by decide +kernel) (by kernel_rfl)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem unlock (live : Live img b u.mem a word inv) (out : Finished b u t word inv)
    (root : t.regs.get 8 = Slot.va a 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.finishedPCAt .kernel)
      (t.own cpu) unlockRows nextPC (z.own cpu) ∧ Unlocked b z inv a := by
  have access := Tree.access cpu hc b rsw
  have ready := dropReady live out
  obtain ⟨v,call,drop⟩ := Drop.runFrom cpu hc image access ready (callRun ready.stack)
  obtain ⟨w,release,back⟩ := Release.Branch.Base.run (rsw := rsw) (allow := fun q => q = leaf inv)
    cpu hc image p cov ram (releaseInput live out drop p) rfl
  have addr : jumpPc (v.regs.get 1) = dropReturnPC := by rw [drop.link]; decide +kernel
  rw [addr] at release
  have tests := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (checkRun p drop back)
  exact ⟨_,(call.append release).append tests,released live out p drop back (Empty.post w) root⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
