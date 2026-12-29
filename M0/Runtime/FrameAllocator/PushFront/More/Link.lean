import M0.Runtime.FrameAllocator.PushFront.More.Proof
import M0.Runtime.FrameAllocator.PushFront.More.Front

/-! The occupied path works with any length, byte count and tail.
Both descriptor translations are acquired from the same tree. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {prev id len total tail : PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)

include hc bank

theorem pathAt (access : Mapped.Access cpu cfg K)
    (dyn : ∀ j, j < 8 → Claim.Dynamic cpu cfg K (Slot.va lo j) (Slot.pa b lo j))
    (prior : Claim.Dynamic cpu cfg K (Slot.va prev 1) (Slot.pa b prev 1))
    (l : Layout b lo k) (d : Layout b prev k)
    (h : Ready b r s lo k prev id len total tail)
    (nz : Unused.cursor prev ≠ 0)
    (sep : apart (Slot.pa b lo 0) 64 (Slot.pa b prev 1) 8) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post b r s t lo k prev id len total tail := by
  have pos := l.position 7
  have enter := front cpu hc bank access dyn prior h nz (by unfold apart at sep ⊢; omega)
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (Early.run_chain (countRun l d h) (restoreRun l d h))
  exact ⟨_,enter.append finish,postOf l d h sep⟩

variable {rsw : Nat → BitVec 2} (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)

include p cov ram

theorem path (h : Ready b r s lo k prev id len total tail) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows exitPC (t.own cpu) ∧ Post b r s t lo k prev id len total tail :=
  pathAt cpu hc bank (Tree.access cpu hc b rsw) (Slot.dynamic cpu hc p cov ram h.frame)
    (Slot.dynamic cpu hc p cov ram h.prior 1 (by decide)) (layout p h.frame h.small)
    (layout p h.prior h.small) h (cursor_ne p cov h.prior) (distinct p h.frame h.prior h.diff 1)

theorem valid (h : Ready b r s lo k prev id len total tail) :
    (contract (GF := GF) cpu b r s lo k prev id len total tail).Valid phys
      (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  obtain ⟨t,run,post⟩ := path (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply run.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.PushFront.More
