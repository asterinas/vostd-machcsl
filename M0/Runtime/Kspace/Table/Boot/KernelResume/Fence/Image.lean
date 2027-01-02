import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Rebuild

/-! Recover the complete image mapping after both fences. Each lookup
can borrow an arbitrary installed image PTE and then close the page with
the actual hardware-maintained A bit. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {real : BootImage} {rsw : Nat → BitVec 2}

def mappedImage (b : BootConfig) (r : FreeRAM) (a : PAddr) (d : BitVec 1)
    (cpu : CPU) (writes : Bool) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ (permanent b r a).ptrs Fence.vpn 3 ∗ leafPage b r a d writes ∗
  ∃ tlb, Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜imageResident (permanent b r a) d writes tlb⌝

def imageToken (writes : Bool) (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (cpu : CPU) (rsw : Nat → BitVec 2) : IProp GF := iprop%
  mappedImage b r a (Tree.ad word) cpu writes ∗
  inactive b rsw ∗ rest b r a word 3 ∗ rest b r a word 2 ∗ rest b r a word 1 ∗
  real.pool (KernelMap.remaining (leftover b r a)).pool.free ∗ retained b r a word parent

abbrev fresh (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (cpu : CPU) (rsw : Nat → BitVec 2) : IProp GF :=
  imageToken false b real r a word parent cpu rsw

abbrev writable (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (cpu : CPU) (rsw : Nat → BitVec 2) : IProp GF :=
  imageToken true b real r a word parent cpu rsw

theorem writableOf {cpu : CPU} :
    fresh (GF := GF) b real r a word parent cpu rsw ⊢ writable b real r a word parent cpu rsw := by
  unfold fresh writable imageToken mappedImage leafPage
  iintro ⟨⟨Hctx,Hptr,⟨%f,%ok,Hpage⟩,%tlb,Htlb,%tracked⟩,Hr⟩
  iframe Hr Hctx Hptr
  isplitl [Hpage]
  · iexists f
    iframe Hpage
    ipureintro
    exact ok.allow
  iexists tlb
  iframe Htlb
  ipureintro
  exact tracked.allow

theorem freshOf (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) {cpu : CPU} :
    afterFence (GF := GF) b real r a word parent cpu rsw ⊢
      fresh b real r a word parent cpu rsw := by
  unfold afterFence Fence.cleared remainder fresh imageToken mappedImage
  iintro ⟨⟨Hctx,Hptr,%ad,%tlb,Hcode,Htlb,%⟨old,clean⟩⟩,Hi,H3,H2,H1,H0,Hp,Hrest⟩
  have inside : underImage Fence.vpn := ⟨fun _ _ _ => rfl,by decide +kernel⟩
  have init : Leaves (Tree.ad word) (tableData b r a word 0) := Leaves.initial _ _
  have merge := (h.frames yes small).rebuildLeaf (GF := GF) init inside old (.inl rfl)
  rw [show imagePage Fence.vpn = Fence.ppn by decide +kernel] at merge
  iframe Hi H3 H2 H1 Hp Hrest Hctx Hptr
  isplitl [Hcode H0]
  · iapply merge
    unfold rest
    iframe Hcode H0
  iexists tlb
  iframe Htlb
  ipureintro
  exact fun i e get stage => (clean i e get stage).elim

theorem imageCtx (cpu : CPU) {writes : Bool} :
    imageToken (GF := GF) writes b real r a word parent cpu rsw ⊢
    ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ imageToken writes b real r a word parent cpu rsw) := by
  unfold imageToken mappedImage
  iintro ⟨⟨Hctx,Hp⟩,Hr⟩
  iframe Hctx
  iintro Hctx
  iframe Hctx Hp Hr

theorem freshCtx (cpu : CPU) : fresh (GF := GF) b real r a word parent cpu rsw ⊢
    ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ fresh b real r a word parent cpu rsw) :=
  imageCtx cpu

theorem writeCtx (cpu : CPU) : writable (GF := GF) b real r a word parent cpu rsw ⊢
    ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ writable b real r a word parent cpu rsw) :=
  imageCtx cpu

def borrowed (writes : Bool) (b : BootConfig) (r : FreeRAM) (a : PAddr) (d : BitVec 1) (cpu : CPU)
    (v : ImageVPN) : IProp GF :=
  BootFetch.flexible cpu .sv48 (permanent b r a) v (imagePage v) d (dirtyAllowed writes d)
    (imageResident (permanent b r a) d writes)

theorem Frames.focus (frames : Frames b r a) (cpu : CPU) (d : BitVec 1)
    (writes : Bool) {v : ImageVPN} (inside : underImage v) :
    mappedImage (GF := GF) b r a d cpu writes ⊢
      borrowed writes b r a d cpu v ∗ (borrowed writes b r a d cpu v -∗ mappedImage b r a d cpu writes) := by
  unfold mappedImage borrowed BootFetch.flexible
  rw [show PagingMode.sv48.rootLevel = 3 from rfl,common _ inside]
  unfold leafPage
  iintro ⟨Hctx,Hptr,⟨%f,%ok,Hblock⟩,%tlb,Htlb,%track⟩
  obtain ⟨ad,δ,old,validD,eq⟩ := ok.lookup inside
  have bound := (vpnIdx v 0).isLt
  have split := (expose (GF := GF) (tableFrame b r a 0) f (vpnIdx v 0).toNat
    4096 (by omega)).1
  rw [eq,← frames.address 0 (by decide)] at split
  icases split $$ Hblock with ⟨Hleaf,Hrest⟩
  isplitl [Hctx Hptr Hleaf Htlb]
  · iframe Hctx Hptr
    iexists ad,δ,tlb
    iframe Hleaf Htlb
    ipureintro
    exact ⟨old,validD,track⟩
  iintro ⟨Hctx,Hptr,%new,%δnew,%now,Hleaf,Htlb,%⟨valid,changed,tracked⟩⟩
  iframe Hctx Hptr
  isplitl [Hleaf Hrest]
  · have merge := frames.rebuildLeaf (GF := GF) ok inside valid changed
    unfold leafPage at merge
    iapply merge
    iframe Hleaf Hrest
  iexists now
  iframe Htlb
  ipureintro
  exact tracked

end M0.Runtime.Kspace.Table.Boot.KernelStart
