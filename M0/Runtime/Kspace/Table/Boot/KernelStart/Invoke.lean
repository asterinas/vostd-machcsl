import M0.Runtime.Kspace.Table.Boot.KernelStart.Link
import M0.Runtime.Kspace.Table.Boot.KernelMap.First

/-! Distinguish the descriptor and kernel calls even though both arrive at cursor_map. -/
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

def prepared (b : BootConfig) := decide ((following b).bytes = 0) && funded b
def invokePC (b : BootConfig) := if prepared b then KA.cursorMap else endpoint b
def invokeRows := program ++ KernelMap.firstRows

structure Invoked (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : if prepared b then
    ∃ v, Checked img b s v r a x word parent ∧ KernelMap.Mapping img b z a word (leftover b r a)
    else Checked img b s z r a x word parent

theorem Invoked.kernel (h : Invoked img b s z r a x word parent) (ok : prepared b = true) :
    KernelMap.Mapping img b z a word (leftover b r a) := by
  have tr := h.trace
  rw [ite_eq_left ok] at tr
  exact tr.choose_spec.2

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)

include hc image p ram in
theorem afterBuild (h : Checked img b s v r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (endpoint b)
      iprop(v.own cpu ∗ assets b real r a word parent) KernelMap.firstRows (invokePC b)
      iprop(∃ q : PAddr, ∃ z : State, ⌜Invoked img b s z r a x word q⌝ ∗
        z.own cpu ∗ assets b real r a word q) := by
  by_cases yes : prepared b = true
  · obtain ⟨done,enough⟩ := Bool.and_eq_true_iff.mp yes
    have last := of_decide_eq_true done
    obtain ⟨t,ready,built⟩ := h.constructed last enough
    obtain ⟨_,called⟩ := ready.call
    have path := KernelMap.first (rsw := rsw) cpu hc image p ram called built ready.rootValue
    rw [invokePC,ite_eq_left yes,endpoint,ite_eq_left last,ite_eq_left enough]
    apply (path.frame _).consequence .rfl
    iintro ⟨⟨%z,%out,Hown⟩,Hassets⟩
    iexists parent,z
    iframe Hown Hassets
    ipureintro
    exact ⟨by rw [ite_eq_left yes]; exact ⟨v,h,out⟩⟩
  rw [invokePC,ite_eq_right yes]
  have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
    cpu cfg (endpoint b) iprop(v.own cpu ∗ assets b real r a word parent)
  refine Replay.Program.embedTransition ?_ (List.nil_subset _)
  apply path.consequence .rfl
  iintro H
  iexists parent,v
  iframe H
  ipureintro
  exact ⟨by rw [ite_eq_right yes]; exact h⟩

include hc image p cov ram in
theorem invoke (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) invokeRows (invokePC b)
      iprop(∃ parent : PAddr, ∃ z : State, ⌜Invoked img b s z r a x word parent⌝ ∗
        z.own cpu ∗ assets b real r a word parent) := by
  have first := verify (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa region
  refine first.append ?_
  intro prog ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%q,%v,%batch,Hown⟩,HΦ⟩
  iapply afterBuild (rsw := rsw) (real := real) cpu hc image p ram batch prog ok
  iframe Hw Hc Hclk Hp HT Hown HΦ


end M0.Runtime.Kspace.Table.Boot.KernelStart
