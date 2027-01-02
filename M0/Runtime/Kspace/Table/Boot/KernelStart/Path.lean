import M0.Runtime.Kspace.Table.Boot.KernelStart.Final

/-! Apply the linked image loop only to the kernel request. Short cache and descriptor tails retain their exact entry conditions. -/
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
variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem complete (h : Invoked img b s v r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (invokePC b)
      iprop(v.own cpu ∗ assets b real r a word parent)
      (storeRows ++ closeRows) (referencePC b)
      iprop(∃ q : PAddr, ∃ z : State, ⌜Reached img b s z r a x word q⌝ ∗
        z.own cpu ∗ outputPages b real r a word q) := by
  have fill := write (rsw := rsw) (real := real) cpu hc image p cov ram h
  refine fill.bind (own := fun t : State => iprop(t.own cpu ∗ outputPages b real r a word parent)) ?_
  intro t done
  have path := finish (rsw := rsw) cpu hc image p cov ram done
  apply (path.frame _).consequence .rfl
  iintro ⟨⟨%z,%reach,Hz⟩,Hp⟩
  iexists parent,z
  iframe Hz Hp
  ipureintro
  exact reach

theorem mapImage (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) finalRows (referencePC b)
      iprop(∃ parent : PAddr, ∃ z : State, ⌜Reached img b s z r a x word parent⌝ ∗
        z.own cpu ∗ outputPages b real r a word parent) := by
  have first := invoke (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa region
  refine first.append ?_
  intro prog ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%q,%v,%batch,Hown⟩,HΦ⟩
  iapply complete (rsw := rsw) (real := real) cpu hc image p cov ram batch prog ok
  iframe Hw Hc Hclk Hp HT Hown HΦ

end M0.Runtime.Kspace.Table.Boot.KernelStart
