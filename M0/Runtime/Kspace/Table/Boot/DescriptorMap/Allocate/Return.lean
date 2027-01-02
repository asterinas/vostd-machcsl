import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Preserve

/-! Allocating a child returns Some(guard) in a0 and a1. Both the
parent guard and the child guard are still live at the return site. -/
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

theorem returned (h : Invocation img b owner c a fresh old word l n d sp ref i xs) (p : Plan b)
    (prepared : Prepared img b c t a fresh old l n d sp ref i xs)
    (store : AllocEntry.Install.PostAt b t y a sp ref (Encode.encoded fresh 0) n) :
    AllocEntry.Restorable c.regs y d ∧
      Completion img b owner c (AllocEntry.returned c.regs y) a fresh old word l n d sp ref xs := by
  obtain ⟨locks,claimed,stock⟩ := retained h p prepared store
  obtain ⟨v,hit,packed⟩ := prepared.trace
  have back := callbackReturnAt (img := img) (c := c) (ref := ref) p h.site h.call.stack h.call.space
    hit packed h.call.frame h.toInputs.distinct store
  exact ⟨back.ready,⟨y,back,rfl⟩,store.frame,locks h.toInputs.distinct h.held,
    store.count,claimed,stock,hit.debit,locks,idleKept h p prepared store⟩

theorem Completion.cursor
    (h : Completion img b owner c z a fresh old word l 0 (Cursor.Child.depth d) (arg d) (refPtr d) xs)
    (p : Plan b) (pre : Request b s u a l rank d source hi i)
    (sent : Cursor.Child.SentAt b s c a l rank d source hi i) (deep : 384 ≤ d) :
    Returned img b owner s z a fresh old word l rank d source hi xs := by
  obtain ⟨y,back,rfl⟩ := h.trace
  obtain ⟨stack,ra,_,_,_,desc,tag,kept⟩ := sent.registers
  obtain ⟨_,_,args,_⟩ := sent.locked p
  have same := AllocEntry.restored back.ready
  refine ⟨(same 2 (by decide)).trans stack,(same 1 (by decide)).trans ra,
    back.tag,back.value,(same 20 (by decide)).trans tag,(same 22 (by decide)).trans desc,?_,
    h.parent,h.count,h.claim,h.stock,h.debit,back.space,locals (y := y) pre.layout deep args back,
    h.guard,fun prior => saved (y := y) pre sent p deep back prior,
    inheritedAt (y := y) p pre sent deep back h.idle⟩
  intro k hk
  have safe : ∀ k ∈ ([3,8,9,18,19,21,23,24,25,26,27] : List (BitVec 5)),
      k ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  exact (same k (safe k hk)).trans (kept k hk)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem publish (h : Invocation img b owner c a fresh old word l n d sp ref i xs)
    (prepared : Prepared img b c t a fresh old l n d sp ref i xs)
    (dest : PAddr) (ra : jumpPc (c.regs.get 1) = dest) (f : Bytes) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.reprReturn
      iprop(t.own cpu ∗ block a 4096 f) publishRows dest
      iprop(z.own cpu ∗ block a 4096 (AllocEntry.Install.updated f i (Encode.encoded fresh 0))) ∧
      Completion img b owner c z a fresh old word l n d sp ref xs := by
  obtain ⟨y,path,store⟩ := AllocEntry.Install.runAt (rsw := rsw) cpu hc image p cov ram
    prepared.input f
  obtain ⟨ready,out⟩ := returned h p prepared store
  have leave := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (AllocEntry.leaveRun ready)
  rw [ra] at leave
  exact ⟨_,path.append (leave.frame _),out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
