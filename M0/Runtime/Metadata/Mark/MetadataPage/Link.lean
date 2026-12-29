import M0.Runtime.Metadata.Mark.MetadataPage.Proof
import M0.Runtime.Metadata.ReturnMeta.Link

/-! Expose the returned pair, the caller's live stack and the
updated descriptor stock at the success epilogue. -/
namespace M0.Runtime.Metadata.Mark.MetadataPage
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools
open Iris Iris.BI Iris.ProofMode
open FrameMeta (metaSP)
open Cursors (afterMetadata)
open PadIntegral (Read)

variable {b : BootConfig} {c : Cursors} {done : List Kind} {n : Nat}
    {r : FreeRAM} {s t : State}

theorem Post.shape (post : Post b c done s t) : Shape s.mem t.mem :=
  post.trace.shape

theorem Post.gp (post : Post b c done s t) : t.regs.get 3 = s.regs.get 3 :=
  post.trace.regs 3

theorem Post.ok (post : Post b c done s t) : Read imageBank t.mem (metaSP+88) 1 0 :=
  post.trace.ok

theorem Post.lo (post : Post b c done s t) :
    Read imageBank t.mem (metaSP+96) 8 (Scan.metadata b).lo :=
  post.trace.lo

theorem Post.hi (post : Post b c done s t) :
    Read imageBank t.mem (metaSP+104) 8 (Scan.metadata b).hi :=
  post.trace.hi

theorem Post.keep {a k x} (post : Post b c done s t) (p : Plan b)
    (old : Report.Word s.mem a k x)
    (push : apart (physical (Unused.sp+24)) 104 a k := by decide +kernel)
    (spill : apart (physical Unused.sp) 8 a k := by decide +kernel)
    (result : apart (physical resultAddr) 24 a k := by decide +kernel)
    (before : a.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Report.Word t.mem a k x :=
  post.trace.keep p old push spill result before

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) (stock : Stock b c done s.mem)
    (new : .descriptors ∉ done) (sp : s.regs.get 2 = metaSP) :
    (contract (GF := GF) cpu b c done s).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,execution,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply pages stock new sp
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence execution .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

structure Complete (b : BootConfig) (c : Cursors) (done : List Kind) (s t : State) : Prop where
  trace : ∃ u regs, Post b c done s u ∧ Caller.Saved regs u.mem ∧
    ReturnMeta.Post regs u t (Scan.metadata b)

namespace Complete

theorem stock (h : Complete b c done s t) : Stock b c (.descriptors :: done) t.mem := by
  obtain ⟨_,_,step,_,out⟩ := h.trace
  rw [out.mem]
  exact step.stock

theorem gp (h : Complete b c done s t) : t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,_,step,_,out⟩ := h.trace
  exact out.gp.trans step.gp

theorem sp (h : Complete b c done s t) : t.regs.get 2 = KernelInit.linked.second := by
  obtain ⟨_,_,_,save,out⟩ := h.trace
  exact (out.regs 2 (by decide)).trans save.stack

theorem ret (h : Complete b c done s t) : t.regs.get 1 = ReturnMeta.exitPC := by
  obtain ⟨_,_,_,save,out⟩ := h.trace
  exact (out.regs 1 (by decide)).trans save.ret

theorem lo (h : Complete b c done s t) : t.regs.get 10 = (Scan.metadata b).lo := by
  obtain ⟨_,_,_,_,out⟩ := h.trace
  exact out.lo

theorem hi (h : Complete b c done s t) : t.regs.get 11 = (Scan.metadata b).hi := by
  obtain ⟨_,_,_,_,out⟩ := h.trace
  exact out.hi

theorem shape (h : Complete b c done s t) : Shape s.mem t.mem := by
  obtain ⟨_,_,step,_,out⟩ := h.trace
  rw [out.mem]
  exact step.shape

theorem keep {a k x} (h : Complete b c done s t) (p : Plan b)
    (old : Report.Word s.mem a k x)
    (push : apart (physical (Unused.sp+24)) 104 a k := by decide +kernel)
    (spill : apart (physical Unused.sp) 8 a k := by decide +kernel)
    (result : apart (physical resultAddr) 24 a k := by decide +kernel)
    (before : a.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Report.Word t.mem a k x := by
  obtain ⟨_,_,step,_,out⟩ := h.trace
  rw [out.mem]
  exact step.keep p old push spill result before

end Complete

theorem complete [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) (stock : Stock b c done s.mem)
    (new : .descriptors ∉ done) (sp : s.regs.get 2 = metaSP) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) fullRows ReturnMeta.exitPC (t.own cpu) ∧ Complete b c done s t := by
  obtain ⟨u,body,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply pages stock new sp
  obtain ⟨regs,saved⟩ := post.stock.saved
  have ready : ReturnMeta.Ready regs u (Scan.metadata b) :=
    ⟨saved,post.sp,post.ok,post.lo,post.hi⟩
  obtain ⟨t,finish,out⟩ := ReturnMeta.run ready
  have back := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ finish
  exact ⟨t,body.append back,⟨u,regs,post,saved,out⟩⟩

end M0.Runtime.Metadata.Mark.MetadataPage
