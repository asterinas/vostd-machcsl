import M0.Runtime.Kspace.Table.Boot.KernelStart.Proof

/-! The third cursor reuses the same instruction windows as the second. -/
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

theorem verify (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) program (endpoint b)
      iprop(∃ parent : PAddr, ∃ z : State, ⌜Checked img b s z r a x word parent⌝ ∗
        z.own cpu ∗ assets b real r a word parent) := by
  have first := DescriptorMap.Regions.verify (rsw := rsw) (real := real)
    cpu hc image p cov ram elf h small isa region
  have used : DescriptorMap.Regions.program ++ KernelMap.fullRows ⊆ program :=
    List.append_subset.mpr ⟨List.Subset.refl _,included⟩
  refine Replay.Program.embedTransition (first.append ?_) used
  intro prog ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%q,%v,%batch,Hown⟩,HΦ⟩
  iapply start (rsw := rsw) (real := real) cpu hc image p cov ram elf small batch prog ok
  iframe Hw Hc Hclk Hp HT Hown HΦ


end M0.Runtime.Kspace.Table.Boot.KernelStart
