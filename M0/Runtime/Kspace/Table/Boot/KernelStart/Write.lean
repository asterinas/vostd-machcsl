import M0.Runtime.Kspace.Table.Boot.KernelStart.Store

/-! The two calls to cursor_map have the same PC. Use the completed descriptor range and the cache count to distinguish them. -/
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

def filledPC (b : BootConfig) := if prepared b then Loop.finishedPCAt .kernel else invokePC b

structure Filled (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : if prepared b then
    ∃ v, Invoked img b s v r a x word parent ∧ Stored img b t a word (leftover b r a)
    else Invoked img b s t r a x word parent

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def otherPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  let stock := leftover b r a
  iprop(block a 4096 (result b r a).page ∗
    block (kernelPage b r a) 4096 (KernelMap.parentPage stock) ∗
    block (Attach.fresh stock) 4096 (KernelMap.middlePage stock) ∗
    real.pool (KernelMap.remaining stock).pool.free ∗ retained b r a word parent)

def outputPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  if prepared b then
    iprop(block (KernelMap.leaf (leftover b r a)) 4096 (contents (leftover b r a) word) ∗
      otherPages b real r a word parent)
  else assets b real r a word parent

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem write (h : Invoked img b s v r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (invokePC b)
      iprop(v.own cpu ∗ assets b real r a word parent) storeRows (filledPC b)
      iprop(∃ t : State, ⌜Filled img b s t r a x word parent⌝ ∗
        t.own cpu ∗ outputPages b real r a word parent) := by
  by_cases yes : prepared b = true
  · obtain ⟨done,enough⟩ := Bool.and_eq_true_iff.mp yes
    have last := of_decide_eq_true done
    have path := store (rsw := rsw) cpu hc image p cov ram (h.kernel yes)
    rw [filledPC,ite_eq_left yes,invokePC,ite_eq_left yes,outputPages,ite_eq_left yes,
      assets,ite_eq_left last,ite_eq_left enough]
    apply (path.frame (otherPages b real r a word parent)).consequence
    · dsimp only [KernelMap.tables,otherPages]
      iintro ⟨Hv,⟨Hr,Htop,Hmiddle,Hleaf,Hpool⟩,Hrest⟩
      iframe Hv Hleaf Hr Htop Hmiddle Hpool Hrest
    iintro ⟨⟨%t,%out,Hown,Hleaf⟩,Hrest⟩
    iexists t
    iframe Hown Hleaf Hrest
    ipureintro
    exact ⟨by rw [ite_eq_left yes]; exact ⟨v,h,out⟩⟩
  rw [filledPC,ite_eq_right yes,outputPages,ite_eq_right yes]
  have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
    cpu cfg (invokePC b) iprop(v.own cpu ∗ assets b real r a word parent)
  refine Replay.Program.embedTransition ?_ (List.nil_subset _)
  apply path.consequence .rfl
  iintro H
  iexists v
  iframe H
  ipureintro
  exact ⟨by rw [ite_eq_right yes]; exact h⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
