import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Proof

/-! Frame the spill slot and Once fields across the descriptor AMO.
The successor PC identifies the overflow path separately. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)
open FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {b : BootConfig} {s t u : State} {sp a n : PAddr} {rsw : Nat → BitVec 2}

theorem preserved (p : Plan b) (h : Slot.Frame b a)
    (fits : Fits sp) : apart (physical (slot sp)) 8 (Slot.pa b a 5) 8 :=
  .inl (Nat.le_trans fits.2 (Nat.le_trans (by decide +kernel) (h.afterData p)))

theorem ready (p : Plan b) (h : Post s t sp (Slot.va a 0)) (fits : Fits sp)
    (f : Slot.Frame b a) (word : Word s.mem (Slot.pa b a 5) 8 n) : Ready b t a n := by
  refine ⟨f,h.root,h.inc,?_,h.writes.keep word (preserved p f fits)⟩
  rw [h.ref,Slot.va,BitVec.add_zero]
  rfl

theorem Prepared.saved (h : Prepared b t u a n) (p : Plan b)
    (f : Slot.Frame b a) (fits : Fits sp) (post : Post s t sp (Slot.va a 0)) :
    Read imageBank u.mem (slot sp) 8 backPC := by
  have sep := preserved p f fits
  exact ⟨post.saved.1,h.writes.keep post.saved.2 (by unfold apart at *; omega)⟩

theorem Prepared.fields (h : Prepared b t u a n) (p : Plan b)
    (f : Slot.Frame b a) (post : Post s t sp (Slot.va a 0)) :
    Fields u.mem (Slot.va a 0) :=
  ⟨h.writes.keep post.data (.inr (Nat.le_trans (by decide +kernel) (f.afterData p))),
    h.writes.keep post.flag (.inr (Nat.le_trans (by decide +kernel) (f.afterData p)))⟩

theorem success (h : Ready b t a n) (small : n < maximum) :
    Prepared b t (packed b t a n) a n := by
  refine ⟨Writes.store _ _ _ _,same ⟨_,h.count⟩ _,?_,fun _ => ⟨rfl,rfl⟩,fun bad => (bad small).elim⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨x,y,z,w⟩ := hk
  simp only [packed,decoded,tested,claimed,State.set,RegMap.get,RegMap.set,
    ite_eq_right x,ite_eq_right y,ite_eq_right z,ite_eq_right w,
    ite_eq_right (show k ≠ 10#5 from x),ite_eq_right (show k ≠ 12#5 from z)]

theorem overflow (h : Ready b t a n) (large : ¬ n < maximum) :
    Prepared b t (tested b t a n) a n := by
  refine ⟨Writes.store _ _ _ _,same ⟨_,h.count⟩ _,?_,fun ok => (large ok).elim,fun _ => ⟨h.root,rfl⟩⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨_,_,z,w⟩ := hk
  simp only [tested,claimed,State.set,RegMap.get,RegMap.set,ite_eq_right z,ite_eq_right w]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem valid (h : Ready b t a n) :
    (contract (GF := GF) cpu b t a n).Valid phys (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  have access := Tree.access cpu hc b rsw
  have step := claim (rsw := rsw) cpu hc p cov ram h
  have test := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (checkRun b t a n)
  have path := step.append test
  unfold Binary.Contract.Valid
  dsimp only [contract,endpoint]
  by_cases good : n < maximum
  · rw [ite_eq_left good] at path ⊢
    have tail := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
      (execute h (bound p cov h.frame))
    apply (path.append tail).consequence .rfl
    iintro H
    iexists packed b t a n
    iframe H
    ipureintro
    exact success h good
  rw [ite_eq_right good] at path ⊢
  refine Replay.Program.embedTransition (path.consequence .rfl ?_) (List.subset_append_left ..)
  iintro H
  iexists tested b t a n
  iframe H
  ipureintro
  exact overflow h good

theorem run (h : Post s t sp (Slot.va a 0)) (f : Slot.Frame b a)
    (word : Word s.mem (Slot.pa b a 5) 8 n) (fits : Fits sp := by decide +kernel) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg refPC (t.own cpu) rows (endpoint n)
      iprop(∃ u : State, ⌜Prepared b t u a n⌝ ∗ u.own cpu) :=
  valid cpu hc image p cov ram (ready p h fits f word)


end M0.Runtime.Kspace.Table.Boot.KernelResume.Activate
