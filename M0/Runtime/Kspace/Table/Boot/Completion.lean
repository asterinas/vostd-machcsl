import M0.Runtime.Kspace.Table.Boot.Staged
import M0.Runtime.Kspace.Table.Replenish.Cycle.Boot
import M0.Runtime.Kspace.Table.Replenish.Cycle.Partial

/-! Return from the constructor after all 256 kernel entries have
been installed. For a shorter prefix follow the first uncovered
request to the actual balance, failure or return PC. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
open Iris.BI Iris.ProofMode
open Replenish.Cycle (output rounds issueRows runFor)

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage} {z : State} {regs : RegMap}

def remainingRows := Replenish.Cycle.runRows issueRows ++ Replenish.Cycle.partialRows issueRows

def batches (b : BootConfig) :=
  Replenish.Cycle.prefixLength b depth (Refill.view b) (rounds 263)

def partialResult (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  runFor 263 (linked a) (inventory b r a) (Refill.view b) (Refill.History.first b) (batches b)

def nextPC (b : BootConfig) :=
  if enough b then resumedPC
  else Replenish.boundary (Replenish.Cycle.skip (Refill.view b) (batches b)) depth b.harts

def Completed (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  let out := result b r a
  ∃ regs, (Leave.exitPC regs = resumedPC ∧ SegmentRegs b regs) ∧ regs.get 2 = Next.sp ∧
    Cached.Closed img b regs t a x 4 256 out.cache out.view out.history ∧
    Replenish.Cycle.Installed b a 263 (linked a) (inventory b r a) out ∧
    Replenish.Cycle.RootPage b a r out

def stopSlot (b : BootConfig) := 263 + 8*batches b

def Stopped (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  Replenish.Cycle.RootPage b a r (partialResult b r a) (stopSlot b - 256) ∧
  ∃ regs, Cached.Exhausted img b regs s a depth 263 x 4 7
      (linked a) (inventory b r a) (Refill.view b) (Refill.History.first b) ∧
    Replenish.Cycle.Interrupted img b regs t a depth 263 x 4 7 (linked a)
      (inventory b r a) (Refill.view b) (batches b) (partialResult b r a)

def Progress (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  if enough b then Completed img b t r a x else Stopped img b s t r a x


variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def remaining (b : BootConfig) (real : BootImage) (r : FreeRAM) (a : PAddr) : IProp GF :=
  if enough b then
    iprop(block a 4096 (result b r a).page ∗ Cached.assets real (result b r a).cache)
  else
    iprop(block a 4096 (partialResult b r a).page ∗ Cached.assets real (partialResult b r a).cache)

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem advance (elf : Kspace.ImageOK img) (ordinary : ¬ Refill.recursive b) (hit : Refill.granted b)
    (fund : Captured.Supply b (Mapping.remaining b) r)
    (src : Refill.Source img b z) (prior : Refill.Complete img b z s)
    (ok : Writable (Refill.block b)) (done : Called img b s v (Refill.block b) x) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      iprop(v.own cpu ∗ used real r (Refill.block b)) remainingRows (nextPC b)
      iprop(∃ t : State, ⌜Progress img b v t r (Refill.block b) x⌝ ∗
        t.own cpu ∗ remaining b real r (Refill.block b)) := by
  unfold nextPC Progress remaining
  obtain ⟨regs,ex,back,sp,seg⟩ := staged p cov ordinary hit fund src prior done
  have cb : Replenish.Cycle.Step (GF := GF) img b cpu cfg rsw real issueRows :=
    Replenish.Cycle.issue (rsw := rsw) cpu hc image p cov ram elf.drop real
  have budget := Replenish.Cycle.initial (k := rounds 263) src ordinary (by decide)
  by_cases yes : enough b = true
  · simp only [ite_eq_left yes]
    have last := Replenish.Cycle.certified (rsw := rsw) cpu hc image p cov ram elf.table cb ex
      (by decide +kernel) (by decide) (by decide) (by decide)
      budget yes
    rw [back] at last
    refine Replay.Program.embedTransition (last.consequence ?_ ?_) (List.subset_append_left ..)
    · dsimp only [used,inventory,Cached.assets,Cached.finish,Cached.initial]
      iintro ⟨Hv,Hroot,Hrest⟩
      iframe Hv Hroot Hrest
    unfold result
    iintro ⟨%t,%out,⟨Ht,Hroot⟩,Hrest⟩
    iexists t
    iframe Ht Hroot Hrest
    ipureintro
    exact ⟨regs,⟨back,seg⟩,sp,out.1,out.2,out.2.boot (by decide) p fund cov
      (prior.choose_spec.1.receipt p src) hit ok⟩
  simp only [ite_eq_right yes]
  obtain ⟨short,prefixOK,gap⟩ := Replenish.Cycle.firstGap (b := b) (d := depth)
    (y := Refill.view b) (k := rounds 263) yes
  have last := Replenish.Cycle.interrupt (rsw := rsw) cpu hc image p cov ram elf cb ex
    (by decide +kernel) (by decide) (by decide) (Replenish.Cycle.gapIndex short)
    (budget.shrink short) prefixOK gap
  refine Replay.Program.embedTransition (last.consequence ?_ ?_) (List.subset_append_right ..)
  · dsimp only [used,inventory,Cached.assets,Cached.finish,Cached.initial]
    iintro ⟨Hv,Hroot,Hrest⟩
    iframe Hv Hroot Hrest
  unfold partialResult batches
  iintro ⟨%t,%out,⟨Ht,Hroot⟩,Hrest⟩
  iexists t
  iframe Ht Hroot Hrest
  ipureintro
  exact ⟨out.1.boot (Nat.le_add_right ..) p fund cov (prior.choose_spec.1.receipt p src) hit ok,
    regs,ex,out⟩

end M0.Runtime.Kspace.Table.Boot
