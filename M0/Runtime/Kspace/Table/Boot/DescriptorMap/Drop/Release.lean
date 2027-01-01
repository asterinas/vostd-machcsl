import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Tables
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Complete

/-! Link dfs_release_lock at the destructor tail call to the return
site in init_kernel_page_table. The allocator, ancestors and direct map
come back with the same Iris resources as on entry. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes}

variable {real : BootImage}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem release (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (h : Post b s t (node b r a parent))
    (locks : Locks b s.mem r a parent) (word : PAddr) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ mapped b real r a word parent) Release.Branch.program returnPC
      iprop(z.own cpu ∗ mapped b real r a word parent) ∧
      Release.Branch.Returned b t z (node b r a parent) cursorDepth (allow b r a parent) := by
  obtain ⟨u,path,out⟩ := releaseTables (rsw := rsw) (real := real) cpu hc image p cov ram
    small region done h locks word
  refine ⟨u,?_,out⟩
  unfold mapped
  apply (path.frame iprop(parents b r a parent ∗ rest b r a word parent)).consequence
  · iintro ⟨Hs,Htables,Hrest⟩
    iframe Hs Htables Hrest
  iintro ⟨⟨Hs,Htables⟩,Hrest⟩
  iframe Hs Htables Hrest

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
