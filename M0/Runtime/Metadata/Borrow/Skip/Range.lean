import M0.Runtime.Metadata.Borrow.Skip.Link
import M0.Boot.Paging.MappedLoop

/-! Reuse the same five mapped instructions on a contiguous range
of owned entries. The source can mix invalid entries and leaves. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Walk (loadPC)
open Rust.PostFdt (words)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

def after (s : State) (w : Nat → PAddr) : Nat → State
  | 0 => s
  | n+1 => advance (after s w n) (w n)

theorem progress (s : State) (w : Nat → PAddr) (n : Nat) :
    (after s w n).regs.get 19 = s.regs.get 19 + BitVec.ofNat 64 (8*n) ∧
    (after s w n).regs.get 20 = s.regs.get 20 ∧
    (after s w n).regs.get 21 = s.regs.get 21 ∧ (after s w n).mem = s.mem := by
  induction n with
  | zero => simp [after]
  | succ n ih =>
    refine ⟨?_,ih.2⟩
    change (after s w n).regs.get 19 + 8 = _
    rw [ih.1,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {bank : RamBank} {s : State} {base : PAddr} {w : Nat → PAddr} {n : Nat}

/-- Stop before the first entry outside the range. The last entry in
a page has a different exit edge and is handled separately by ReadyAt true. -/
theorem consecutive (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram)
    (ok : ∀ i < n, Ready bank (after s w i) (w i) ∧
        address (after s w i) = base + BitVec.ofNat 64 (8 * i)) :
    path (GF := GF) cpu cfg loadPC iprop(s.own cpu ∗ words base n w) rows loadPC
      iprop((after s w n).own cpu ∗ words base n w) := by
  induction n with
  | zero => exact (Mapped.done cpu cfg loadPC _).skipSuffix rows
  | succ n ih =>
    obtain ⟨h,eq⟩ := ok n (Nat.lt_succ_self _)
    have step : path (GF := GF) cpu cfg loadPC
        iprop((after s w n).own cpu ∗ bytesPointsTo (address (after s w n)) 8 (DFrac.own 1) (w n))
        rows loadPC
        iprop((after s w (n+1)).own cpu ∗ bytesPointsTo (address (after s w n)) 8 (DFrac.own 1) (w n)) :=
      valid cpu hc covered h
    rw [eq] at step
    have run := (ih fun i hi => ok i (Nat.lt_succ_of_lt hi)).frame
      (bytesPointsTo (base + BitVec.ofNat 64 (8*n)) 8 (DFrac.own 1) (w n))
    have rest := step.frame (words base n w)
    refine (run.reuse (rest.consequence ?_ .rfl)).consequence ?_ ?_
    · iintro ⟨⟨Hs,Hws⟩,Hw⟩
      iframe Hs Hw Hws
    · unfold words
      rw [List.range_succ]
      iintro ⟨Hs,Hws⟩
      icases BigSepL.bigSepL_snoc.1 $$ Hws with ⟨Hws,Hw⟩
      iframe Hs Hws Hw
    unfold words
    rw [List.range_succ]
    iintro ⟨⟨Hs,Hw⟩,Hws⟩
    iframe Hs
    iapply BigSepL.bigSepL_snoc.2
    iframe Hws Hw

end M0.Runtime.Metadata.Borrow.Skip
