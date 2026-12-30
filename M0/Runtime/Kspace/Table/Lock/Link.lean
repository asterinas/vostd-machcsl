import M0.Runtime.Kspace.Table.Lock.Proof
import M0.Runtime.Metadata.Borrow.Slot.Field

/-! The dynamic load and store resolve to the same four bytes of
the descriptor. The shared compare-exchange rule accounts for SC.W
failures, keeping the old word and retrying the same LR.W.AQ. -/
namespace M0.Runtime.Kspace.Table.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {va pa a : PAddr} {x : BitVec 32}
    (cpu : CPU) (hc : Config (GF := GF) cfg)

include hc

theorem retryPath (access : Mapped.Access cpu cfg K) (dyn : Fill.Writable cpu cfg K va pa 4)
    (load : transSpecA cpu cfg K va (.Load .Data) pa) (h : Ready s va pa x) :
    Binary.path phys K cpu cfg lrPC ((prepared s va).own cpu) retry afterPC
      ((acquired s va pa x).own cpu) := by
  let e := exchange va pa dyn.aligned dyn.physical
  let q := ((s.set 12 255).set 13 va).set 11 va
  let r := (((q.set 14 0).set 15 0).set 14 1).regs
  have loop := e.run (prepared s va).regs x (x.signExtend 64 ^^^ 1) cpu cfg hc access
    dyn.ram load dyn.store rfl (compare dyn.aligned dyn.physical r h.clear) (.inl rfl)
  apply Atomic.Update.liftWord (s := prepared s va) (write_ok h.word (x ^^^ 1))
  rw [← payload]
  exact loop

variable (bank : imageBank.Within machine.ram)
include bank

theorem run (access : Mapped.Access cpu cfg K) (dyn : Fill.Writable cpu cfg K va pa 4)
    (load : transSpecA cpu cfg K va (.Load .Data) pa) (h : Ready s va pa x) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      Post s t pa x := by
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun h.address dyn.aligned)
  have middle := retryPath cpu hc access dyn load h
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (leaveRun s va pa h.clear)
  exact ⟨_,(first.append middle).append last,post h⟩

theorem valid (access : Mapped.Access cpu cfg K) (dyn : Fill.Writable cpu cfg K va pa 4)
    (load : transSpecA cpu cfg K va (.Load .Data) pa) (h : Ready s va pa x) :
    (contract (GF := GF) cpu s pa x).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access dyn load h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem runSlot {rsw : Nat → BitVec 2} {b : BootConfig}
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (frame : Slot.Frame b a) (ptr : s.regs.get 10 = Slot.va a 0)
    (word : Word s.mem (Slot.pa b a 0 + 4) 4 x) (clear : x &&& 255 = 0) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu) rows
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post s t (Slot.pa b a 0 + 4) x := by
  have store := Slot.field (rsw := rsw) cpu hc p cov ram frame (j := 0) (i := 4) (n := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact run cpu hc bank (Tree.access cpu hc b rsw) store
    (Slot.translateField cpu hc p cov ram frame (by decide) (by decide) _ (Or.inr (Or.inl rfl)) rfl)
    ⟨congrArg (· + 4) ptr,word,clear⟩

end M0.Runtime.Kspace.Table.Lock
