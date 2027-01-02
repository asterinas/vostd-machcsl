import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Link
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Move

/-! Install the maximal equal-sized run in the first descriptor table. Preserve the page tables and allocator state across the return.
The physical address and the virtual address advance by the same width. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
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
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

def completeRows := rows ++ installedRows

structure BatchMapped (img : Image) (b : BootConfig) (s v : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : ∃ t, Mapping img b s t r a x word parent ∧ Applied img b t v r a word parent

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def mapped (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  iprop(tables b real r a parent (data b word) ∗
    parents b r a parent ∗ rest b r a word parent)

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem returnFirst (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Mapping img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      iprop(t.own cpu ∗ owned b real r a word parent) installedRows (endPC b)
      iprop(∃ q : PAddr, ∃ v : State, ⌜BatchMapped img b s v r a x word q⌝ ∗
        v.own cpu ∗ mapped b real r a word q) := by
  have go := install (rsw := rsw) (real := real) cpu hc image p cov ram elf small region h
  apply (go.frame iprop(parents b r a parent ∗ rest b r a word parent)).consequence
  · unfold owned reserved initialTables
    iintro ⟨Ht,⟨Hpage,Hpool,Hparents⟩,Hrest⟩
    iframe Ht Hpage Hpool Hparents Hrest
  unfold mapped
  iintro ⟨⟨%v,%out,Hv,Htables⟩,Hparents,Hrest⟩
  iexists parent,v
  iframe Hv Htables Hparents Hrest
  ipureintro
  exact ⟨t,h,out⟩

theorem mapBatch (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) completeRows (endPC b)
      iprop(∃ parent : PAddr, ∃ v : State, ⌜BatchMapped img b s v r a x word parent⌝ ∗
        v.own cpu ∗ mapped b real r a word parent) := by
  have first := run (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa region
  refine first.append ?_
  intro prog ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%q,%t,%fact,Hown⟩,HΦ⟩
  iapply returnFirst (rsw := rsw) (real := real) cpu hc image p cov ram elf small region fact prog ok
  iframe Hw Hc Hclk Hp HT Hown HΦ

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
