import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Enter
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Match
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Link

/-! Unify the common-guard, one-child and two-child paths before
checking and replacing the first descriptor PTE. -/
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

def prepareRows := DirectMap.Enter.rows ++ (Walk.belowRows ++ Descend.rows)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem prepare (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Mapping img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      iprop(t.own cpu ∗ initialTables b real r a parent) prepareRows Check.entry
      iprop(∃ u : State, ⌜Destination img b t u r a word parent⌝ ∗
        u.own cpu ∗ tables b real r a parent (fun _ => 0)) := by
  obtain ⟨z,path,entered⟩ := h.enter (rsw := rsw) cpu hc image p small region
  have start := path.frame (initialTables b real r a parent)
  by_cases eq : (width b).tag = (livePage b).tag
  · rw [samePC eq] at start
    apply Binary.path.consequence
      (Replay.Program.embedTransition start (List.subset_append_left ..)) .rfl
    iintro ⟨Hz,Ht⟩
    iexists z
    iframe Hz
    isplitl []
    · ipureintro
      exact entered.destination p small region eq
    iapply initialTables.same eq
    iframe Ht
  obtain ⟨l,v,walkPath,below⟩ := Walk.below (rsw := rsw) cpu hc image p cov ram entered small
    (fun e => eq (congrArg Page.tag e))
  have go := Descend.run (rsw := rsw) (real := real) cpu hc image p cov ram elf small region below
  refine start.append (Binary.path.append ?_ go)
  apply (walkPath.frame (real.pool (inventory b r a).pool.free)).consequence
  · unfold initialTables
    iintro ⟨Hz,Hn,Hpool⟩
    iframe Hz Hn Hpool
  iintro ⟨⟨Hv,Hn⟩,Hpool⟩
  iframe Hv Hn Hpool

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
