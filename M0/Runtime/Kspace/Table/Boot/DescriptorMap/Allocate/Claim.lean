import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Frame

/-! Dispatch through the kernel's allocator object, consume a cache
entry and claim its descriptor. Clearing the page requires actual
ownership of its old bytes. The encoder then returns a non-leaf PTE. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {l : BitVec 8} {rank : PAddr} {i d : Nat} {xs : List PAddr}

variable {sp ref : PAddr} {n : BitVec 16}

theorem prepare (h : Invocation img b owner c a fresh old word l n d sp ref i xs) (p : Plan b)
    (hit : Hit img b c v a fresh old l d sp ref xs)
    (packed : AllocEntry.Success.Packed b v t fresh d l) :
    Prepared img b c t a fresh old l n d sp ref i xs := by
  refine ⟨⟨v,hit,packed⟩,?_⟩
  have keep := callbackKeepAt p h.site.lower hit packed h.call.frame h.toInputs.distinct
  have high := Nat.le_trans h.call.room.below
    (Nat.le_trans (by decide +kernel) (h.call.frame.afterDataAt p 0 (by decide)))
  have oldCount := (h.call.room.writes c).keep h.count (.inl high)
  have current := keep.keep oldCount (.inr (.inl ⟨Nat.le_refl _,by omega⟩))
  exact callbackInputAt (img := img) (c := c) h.site hit packed keep h.call.frame
    h.parent current h.call.desc h.index h.call.space h.bound h.low h.high

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

omit cov ram in
theorem serve (elf : Kspace.Next.ImageOK img)
    (h : Invocation img b owner c a fresh old word l n d sp ref i xs) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      ((AllocEntry.tested c d a l 0 sp ref).own cpu) serveRows AllocEntry.allocReturn (v.own cpu) ∧
      Hit img b c v a fresh old l d sp ref xs := by
  let u := AllocEntry.tested c d a l 0 sp ref
  have stock := h.stock.stack p (h.call.room.writes c) h.call.room.endBound
  have space : Walk.StackSpace u.mem := fun hit => (h.call.room.writes c).has (h.call.space hit)
  have start := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (AllocEntry.dispatchRun (s := u) stock.constants elf)
  obtain ⟨v,call,_,hit⟩ := cacheHit (rsw := rsw) (s := AllocEntry.forwarded img u)
    (l := l) cpu hc image p h.site.room h.site.lower h.gp rfl rfl rfl rfl rfl space stock.pages
  exact ⟨v,start.append call,hit⟩

theorem claim {P Q : IProp GF} (elf : Kspace.Next.ImageOK img)
    (h : Invocation img b owner c a fresh old word l n d sp ref i xs)
    (g : Bytes) (take : P ⊢ block fresh 4096 g ∗ Q) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop((AllocEntry.tested c d a l 0 sp ref).own cpu ∗ P) claimRows AllocEntry.reprReturn
      iprop(∃ t : State, ⌜Prepared img b c t a fresh old l n d sp ref i xs⌝ ∗
        t.own cpu ∗ block fresh 4096 (fun _ => 0) ∗ Q) := by
  obtain ⟨v,path,hit⟩ := serve (rsw := rsw) cpu hc image p elf h
  have encode := callbackEncode (rsw := rsw) cpu hc image p cov ram hit.input h.region g take
    (Nat.le_trans (by decide) h.site.lower)
  apply ((path.frame P).append encode).consequence .rfl
  iintro ⟨%t,%packed,Ht,Hpage,HQ⟩
  iexists t
  iframe Ht Hpage HQ
  ipureintro
  exact prepare h p hit packed

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
