import M0.Runtime.Kspace.Table.Boot.KernelStart.Spec

/-! Build both lower tables when possible. Otherwise reach the actual allocation request. -/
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

theorem start (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (prev : DescriptorMap.Regions.Checked img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (DescriptorMap.Regions.endpoint b)
      iprop(t.own cpu ∗ output b real r a word parent) KernelMap.fullRows (endpoint b)
      iprop(∃ q : PAddr, ∃ z : State, ⌜Checked img b s z r a x word q⌝ ∗
        z.own cpu ∗ assets b real r a word q) := by
  by_cases last : (following b).bytes = 0
  · have h := prepare p small prev last
    obtain ⟨v,call⟩ := h.call
    have split := view (GF := GF) (real := real) (word := word) h.layout
    unfold reservePages at split
    simp only [DescriptorMap.Regions.endpoint,endpoint,assets,ite_eq_left last]
    by_cases yes : funded b = true
    · have path := KernelMap.build (real := real) (rsw := rsw) cpu hc image p cov ram elf call
        h.root h.layout.rootFrame.aligned h.layout.lookup small h.idle h.gp h.budget (h.credit.mp yes)
      simp only [ite_eq_left yes]
      apply (path.frame (retained b r a word parent)).consequence
      · iintro ⟨Hown,Hout⟩
        icases split $$ Hout with ⟨⟨Hr,Hchild,Hpool⟩,Hrest⟩
        iframe Hrest Hown Hr Hchild Hpool
      iintro ⟨⟨%z,%out,Hown,Htables⟩,Hrest⟩
      iexists parent,z
      iframe Hown Htables Hrest
      ipureintro
      exact ⟨by rw [ite_eq_left last]; exact ⟨t,h,by rw [ite_eq_left yes]; exact out⟩⟩
    have path := KernelMap.enter (rsw := rsw) cpu hc image p cov ram call
      h.root h.layout.rootFrame.aligned h.layout.lookup small h.idle
    simp only [ite_eq_right yes]
    refine Replay.Program.embedTransition ?_ requestIncluded
    apply (path.frame iprop(real.pool (leftover b r a).pool.free ∗ retained b r a word parent)).consequence
    · iintro ⟨Hown,Hout⟩
      icases split $$ Hout with ⟨⟨Hr,Hchild,Hpool⟩,Hrest⟩
      iframe Hown Hr Hchild Hpool Hrest
    iintro ⟨⟨%z,%out,Hown,Hr,Hchild⟩,Hpool,Hrest⟩
    iexists parent,z
    unfold reservePages
    iframe Hown Hr Hchild Hpool Hrest
    ipureintro
    exact ⟨by rw [ite_eq_left last]; exact ⟨t,h,by rw [ite_eq_right yes]; exact out⟩⟩
  simp only [DescriptorMap.Regions.endpoint,endpoint,assets,ite_eq_right last]
  have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
    cpu cfg KA.cursorMap iprop(t.own cpu ∗ output b real r a word parent)
  refine Replay.Program.embedTransition ?_ (List.nil_subset _)
  apply path.consequence .rfl
  iintro H
  iexists parent,t
  iframe H
  ipureintro
  exact ⟨by rw [ite_eq_right last]; exact prev⟩


end M0.Runtime.Kspace.Table.Boot.KernelStart
