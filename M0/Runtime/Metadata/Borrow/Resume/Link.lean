import M0.Runtime.Metadata.Borrow.Resume.Spec
import M0.Runtime.Metadata.Borrow.Traversal.Slot
import M0.Runtime.Metadata.Borrow.Capture.Link
import M0.Runtime.Metadata.Borrow.Setup.Link
import M0.Runtime.Metadata.Borrow.Lookup.Link
import MachCSL.Binary.Bind

/-! Compose the closure and mapping contracts at a live translation
token. The first root lookup uses the PTE returned by the scan. -/
namespace M0.Runtime.Metadata.Borrow.Resume
open MachCSL M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1400000
set_option maxRecDepth 65536

/-- All writes between publication and the first lookup are to
the saved closure and loop variables in the borrower's frame. -/
theorem Post.footprint {s w : State} {b : BootConfig} (h : Post b s w)
    (args : Captured.Args b s) :
    Writes s.mem w.mem (physical (Unwind.rootSP+8)) 96 := by
  obtain ⟨t,u,v,head,setup,index,lookup⟩ := h
  have capture := head.writes
  rw [args.sp] at capture
  have sp : t.regs.get 2 = Unwind.rootSP := by rw [head.regs]; exact args.sp
  rw [lookup.mem,index.mem]
  exact (capture.widen (by decide +kernel) (by decide +kernel)).trans (setup.footprint sp)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {s : State} {b : BootConfig}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (map : Descriptor.covered b) (args : Captured.Args b s) :
    (contract (GF := GF) cpu b s).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  have first := Capture.valid cpu hc bank access args.ready args.positive
  unfold Binary.Contract.Valid at first
  dsimp only [Capture.contract,Segment.contract] at first
  refine first.bindFrame Traversal.ranges ?_
  intro t captured
  have ready := Setup.afterCapture args.sp args.env args.space args.basePtr args.startPtr captured
  have second := Setup.valid cpu hc bank access ready
  unfold Binary.Contract.Valid at second
  dsimp only [Setup.contract,Segment.contract] at second
  refine second.bindFrame Traversal.ranges ?_
  intro u setup
  have live := Index.afterSetup args.sp args.root args.start captured setup
  have third := Index.valid cpu hc bank access live
  unfold Binary.Contract.Valid at third
  dsimp only [Index.contract,Segment.contract] at third
  refine third.bindFrame Traversal.ranges ?_
  intro v index
  have load := Lookup.afterIndex p map args.sp args.base args.positive captured setup index
  have fourth := Lookup.valid cpu hc bank access load 0
  unfold Binary.Contract.Valid at fourth
  dsimp only [Lookup.contract,Segment.Cell.contract] at fourth
  let pte := bytesPointsTo (GF := GF) Lookup.rootPA 8 (DFrac.own 1) 0
  have slot : Traversal.ranges ⊢ pte ∗ (pte -∗ Traversal.ranges) :=
    Traversal.rootSlot (i := 448) (by decide) (by decide)
  refine (fourth.frame iprop(pte -∗ Traversal.ranges)).consequence ?_ ?_
  · iintro ⟨Hv,Htables⟩
    icases slot $$ Htables with ⟨Hp,Hclose⟩
    unfold pte
    iframe Hv Hp Hclose
  iintro ⟨⟨%w,%lookup,Hw,Hp⟩,Hclose⟩
  iexists w
  iframe Hw
  isplit
  · ipureintro
    exact ⟨t,u,v,captured,setup,index,lookup⟩
  iapply Hclose
  iframe Hp

end M0.Runtime.Metadata.Borrow.Resume
