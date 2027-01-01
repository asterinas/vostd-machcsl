import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Proof

/-! A 4 KiB request starting at level three goes around the machine
loop a second time. The newly published level-two page is blank and
already locked, satisfying the same search and allocation contracts. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent root : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory}

theorem leafPC (same : width b = target step) :
    Resume.exitPC step (width b).tag = Check.entry := by
  rw [same]
  cases step <;> decide +kernel

theorem againPC (same : width b = .base) :
    Resume.exitPC .third (width b).tag = Down.comparePC := by
  rw [same]
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem secondStep (elf : Kspace.Next.ImageOK img)
    (h : Finished img b t u root a child word inv .third) (want : width b = .base) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Down.comparePC
      iprop(u.own cpu ∗ block (Attach.fresh inv) 4096 (fun _ => 0) ∗
        real.pool (Attach.spent inv).pool.free)
      (Walk.searchRows ++ onceRows) Check.entry
      iprop(∃ w : State, ⌜Finished img b t w root a (Attach.fresh inv) word (Attach.spent inv) .second⌝ ∗
        w.own cpu ∗ block (Attach.fresh inv) 4096 (Attach.page (Attach.spent inv) (index b .second)) ∗
        block (Attach.fresh (Attach.spent inv)) 4096 (fun _ => 0) ∗
        real.pool (Attach.spent (Attach.spent inv)).pool.free) := by
  obtain ⟨v,search,found⟩ := Walk.run (rsw := rsw) cpu hc image p cov ram (h.vacant want)
  have call := h.next.call p found
  have repeatPath := publish (rsw := rsw) (real := real) cpu hc image p cov ram elf call
  rw [show (firstAim b).page = width b by rfl,leafPC (step := .second) want,show depth .second = .second by rfl] at repeatPath
  refine Binary.path.append ?_ (repeatPath.consequence .rfl ?_)
  · apply (search.frame (real.pool (Attach.spent inv).pool.free)).consequence
    · iintro ⟨Hu,Hpage,Hpool⟩
      iframe Hu Hpage Hpool
    iintro ⟨⟨Hv,Hpage⟩,Hpool⟩
    iframe Hv Hpage Hpool
  iintro ⟨%w,%out,H⟩
  iexists w
  iframe H
  ipureintro
  exact out.1

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
