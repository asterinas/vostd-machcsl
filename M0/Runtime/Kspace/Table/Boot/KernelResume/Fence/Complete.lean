import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Pages

/-! Transfer ownership to the installed page table and execute both
fences. The first lookup may still hit the superseded boot translation. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

theorem firstHit {m : Tree.Model} {rsw : Nat → BitVec 2} {tlb : Tlb} (d : BitVec 1)
    (addr : PAddr) (tr : Tree.Tracked b m rsw tlb) :
    BootFetch.Mixed .sv48 Fence.vpn Fence.ppn d addr tlb := by
  have eq : sameLeafIndices 1 3 (PagingMode.sv48.vpnOf highPC) Fence.vpn :=
    (Mapped.geometry Activate.fencePC (by decide +kernel) (by decide +kernel)).2.1
  exact BootFetch.Mixed.boot (tr.1.1 _ eq) (show 1 ≤ 3 by decide) (by
    change Fence.ppn = pagePpn 1 KA.basePPN Fence.vpn
    decide +kernel)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {real : BootImage} {rsw : Nat → BitVec 2}

theorem Frames.openTree (h : Frames b r a) (cpu : CPU) (yes : prepared b = true) :
    Tree.token (GF := GF) cpu b rsw ∗ outputPages b real r a word parent ⊢
      Fence.token cpu (permanent b r a) (Tree.ad word) (Tree.ad word) ∗
      remainder b real r a word parent rsw := by
  rw [outputPages,ite_eq_left yes]
  unfold Tree.token withRSW PagingMode.bootDual otherPages remainder inactive
  iintro ⟨⟨%m,%content,%live,Hold,Hctx,Hhigh,Hlinear,%tlb,Htlb,%tr⟩,
    Hleaf,Hroot,Htop,Hmiddle,Hpool,Hrest⟩
  have p3 := h.openWord (GF := GF) word 3 (by decide)
  have p2 := h.openWord (GF := GF) word 2 (by decide)
  have p1 := h.openWord (GF := GF) word 1 (by decide)
  have p0 := h.openWord (GF := GF) word 0 (by decide)
  rw [h.pointer 2 (by decide)] at p3
  rw [h.pointer 1 (by decide)] at p2
  rw [h.pointer 0 (by decide)] at p1
  simp only [tableData,tableFrame] at p0 p1 p2 p3
  rw [imageWord _ _ _ Fence.ppn (by decide +kernel) (by
    simp only [Install.Series.Request.target,KernelMap.batch]
    decide +kernel)] at p0
  icases p3 $$ Hroot with ⟨H3,Hr3⟩
  icases p2 $$ Htop with ⟨H2,Hr2⟩
  icases p1 $$ Hmiddle with ⟨H1,Hr1⟩
  icases p0 $$ Hleaf with ⟨H0,Hr0⟩
  isplitl [Hctx H3 H2 H1 H0 Htlb]
  · unfold Fence.token BootFetch.token
    rw [show PagingMode.sv48.rootLevel = 3 from rfl]
    iframe Hctx
    isplitl [H3 H2 H1]
    · simp only [OwnedPath.ptrs,permanent,tableFrame,ptrWithRSW_zero]
      iframe H3 H2 H1
    iexists Tree.ad word,tlb
    iframe H0 Htlb
    ipureintro
    exact ⟨.inl rfl,firstHit _ _ tr⟩
  iframe Hhigh Hlinear Hr3 Hr2 Hr1 Hr0 Hpool Hrest
  iexists m,content
  iframe Hold
  ipureintro
  exact live

variable [BootWindow] {cfg : MConf}

theorem flush (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) :
    Binary.transition phys (Tree.token (GF := GF) cpu b rsw)
      (afterFence b real r a word parent cpu rsw) cpu (finalConfig b a cfg) (finalPC b)
      iprop(u.own cpu ∗ outputPages b real r a word parent) Fence.rows Activate.finishPC (u.own cpu) := by
  obtain ⟨_,_,satp⟩ := h.active yes
  have frames := h.frames yes small
  rw [finalPC,finalConfig,ite_eq_left yes,ite_eq_left yes]
  have valid := Fence.valid (path := permanent b r a) (a := Tree.ad word) (d := Tree.ad word)
    cpu (KernelResume.Switch.configured hc (Tree.ppn a)) (frames.valid ram _) satp.zero
  intro img ok
  specialize valid img ok
  unfold Binary.resumeAt at valid ⊢
  iintro ⟨Hw,Hc,Hclk,Hp,Htree,⟨Hu,Hpages⟩,HΦ⟩
  icases frames.openTree cpu yes $$ [Htree Hpages] with ⟨HT,HR⟩
  · iframe Htree Hpages
  iapply valid
  iframe Hw Hc Hclk Hp HT Hu
  iintro Hc Hclk Hp HT Hu
  iapply HΦ $$ Hc Hclk Hp [HT HR] Hu
  unfold afterFence
  iframe HT HR

end M0.Runtime.Kspace.Table.Boot.KernelStart
