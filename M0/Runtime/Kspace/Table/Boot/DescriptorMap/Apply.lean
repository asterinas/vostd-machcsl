import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Prepare
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Boundary

/-! The descriptor request supplies the initial state for the
same-table loop, regardless of how the first guard was acquired. -/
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

abbrev data (b : BootConfig) (word : PAddr) :=
  Install.pages (fun _ => 0) (firstIndex b) (Install.Series.pos (width b) (base b)) word
    (mappedLeaves b)

def installedRows := prepareRows ++ Install.Series.rows

abbrev Filled (b : BootConfig) (u v : State) (r : FreeRAM) (a word parent : PAddr) :=
  Install.Series.Result b (batch b r a word parent) u v (mappedLeaves b)

structure Applied (img : Image) (b : BootConfig) (t v : State) (r : FreeRAM)
    (a word parent : PAddr) : Prop where
  trace : ∃ u, Destination img b t u r a word parent ∧ Filled b u v r a word parent

theorem initial (h : Mapping img b s t r a x word parent)
    (ready : Destination img b t u r a word parent) :
    Install.Series.Prepared b (batch b r a word parent) u 0 := by
  have pa : (batch b r a word parent).target 0 = base b := (Install.Series.zero _ _).1
  have va : (batch b r a word parent).address 0 = descriptorStart b := (Install.Series.zero _ _).1
  have len : (batch b r a word parent).bytes 0 = length b := (Install.Series.zero _ _).2
  refine ⟨?_,?_,ready.range.stop,ready.current,ready.gp⟩
  · rw [pa,va,Install.Series.Request.index,Nat.zero_add]
    exact ready.input
  obtain ⟨before,call⟩ := h.request.call
  rw [pa,va,len]
  exact ⟨t,before,call,ready.saved⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem fill (small : Cursor.wide b.limit = false) (region : Backed b)
    (h : Mapping img b s t r a x word parent) (ready : Destination img b t u r a word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Check.entry
      iprop(u.own cpu ∗ tables b real r a parent (fun _ => 0)) Install.Series.rows (endPC b)
      iprop(∃ v : State, ⌜Applied img b t v r a word parent⌝ ∗
        v.own cpu ∗ tables b real r a parent (data b word)) := by
  have go := Install.Series.run (rsw := rsw) cpu hc image p cov ram
    (batchValid p small region) (initial h ready)
  have page : (batch b r a word parent).table (batch b r a word parent).steps = data b word := by
    unfold Install.Series.Request.table Install.Series.Request.target
    rfl
  have addr : (batch b r a word parent).node = destination b r a parent := rfl
  rw [page,addr] at go
  apply (go.frame iprop(real.pool (balance b r a).pool.free ∗ branchPages b r a parent)).consequence
  · unfold tables
    iintro ⟨Hu,Hleaf,Hassets⟩
    iframe Hu Hleaf Hassets
  unfold tables
  iintro ⟨⟨%v,%out,Hv,Hleaf⟩,Hassets⟩
  iexists v
  iframe Hv Hassets Hleaf
  ipureintro
  exact ⟨u,ready,out⟩

theorem install (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Mapping img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      iprop(t.own cpu ∗ initialTables b real r a parent) installedRows (endPC b)
      iprop(∃ v : State, ⌜Applied img b t v r a word parent⌝ ∗
        v.own cpu ∗ tables b real r a parent (data b word)) := by
  have first := prepare (real := real) (rsw := rsw) cpu hc image p cov ram elf small region h
  exact first.bind (own := fun u : State => iprop(u.own cpu ∗ tables b real r a parent (fun _ => 0)))
    (fun _ out => fill cpu hc image p cov ram small region h out)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
