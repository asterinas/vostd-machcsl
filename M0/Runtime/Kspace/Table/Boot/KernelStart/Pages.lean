import M0.Runtime.Kspace.Table.Boot.KernelStart.Budget

/-! Separate the kernel child and the remaining cache from all installed mappings. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open DescriptorMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def written (b : BootConfig) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  if Chain.eligible b then
    let h := Chain.history b r a
    iprop(block (node b r a parent) 4096 h.table ∗ Chain.leafPages word h.leaves)
  else
    iprop(block (destination b r a parent) 4096 (data b word) ∗ branchPages b r a parent)

def retained (b : BootConfig) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  iprop(written b r a word parent ∗ parents b r a parent ∗
    block (a+4096) 4096 (finalTable b r a word) ∗ lowerTables b r a word ∗
    Cached.children (((otherChildren b r a).erase parent).erase (kernelPage b r a)))

def reservePages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a : PAddr) : IProp GF :=
  iprop(block a 4096 (result b r a).page ∗ block (kernelPage b r a) 4096 (fun _ => 0) ∗
    real.pool (leftover b r a).pool.free)

theorem view (layout : DescriptorMap.Linked b r a parent) :
    output (GF := GF) b real r a word parent ⊢ reservePages b real r a ∗ retained b r a word parent := by
  have one := Cursor.Pages.split (GF := GF) layout.inRest
  unfold output reservePages retained written leftover
  split
  · simp only [Chain.assets,Chain.store,DescriptorMap.rest]
    iintro ⟨⟨Ht,Hpool,Hleaf⟩,Hp,Hroot,Hdirect,Hlow,Hused⟩
    icases one.1 $$ Hused with ⟨Hz,Hrest⟩
    iframe Hroot Hz Hpool Ht Hleaf Hp Hdirect Hlow Hrest
  simp only [DescriptorMap.mapped,DescriptorMap.tables,DescriptorMap.rest]
  iintro ⟨⟨Hleaf,Hpool,Ht⟩,Hp,Hroot,Hdirect,Hlow,Hused⟩
  icases one.1 $$ Hused with ⟨Hz,Hrest⟩
  iframe Hroot Hz Hpool Hleaf Ht Hp Hdirect Hlow Hrest

def assets (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  if (following b).bytes = 0 then
    iprop((if funded b then KernelMap.tables real a (kernelPage b r a) (result b r a).page (leftover b r a)
      else reservePages b real r a) ∗ retained b r a word parent)
  else output b real r a word parent


end M0.Runtime.Kspace.Table.Boot.KernelStart
