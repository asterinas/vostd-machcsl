import M0.Runtime.Early.EarlyStart
import M0.Runtime.Early.EarlyObserve

/-! Checked control transfer and projection of the returned FdtNode.
The physical regions besides the stack are recovered without changes. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2400000

def checkReturns (r : RegMap) : Bool :=
  checkWord (r.get 1) (rv_pc% KA.infoSlow [67]) &&
  checkWord (r.get 2) (KA.sp - 0x3190) &&
  checkWord (r.get 5) 0x4 &&
  checkWord (r.get 6) 0xf0 &&
  checkWord (r.get 7) 0x30 &&
  checkWord (r.get 8) KA.earlyInfo &&
  checkWord (r.get 9) (KA.earlyInfo + 0x3070) &&
  checkWord (r.get 10) 0x9b8 &&
  checkWord (r.get 11) (Rust.dtbVA + 0x40) &&
  checkWord (r.get 12) 0xf04 &&
  checkWord (r.get 13) (Rust.dtbVA + 0x584) &&
  checkWord (r.get 14) 0x6 &&
  checkWord (r.get 15) KA.deviceTree &&
  checkWord (r.get 16) (Rust.dtbVA + 0x58c) &&
  checkWord (r.get 17) 0xffffffffffffffff &&
  checkWord (r.get 18) (KA.sp - 0x180) &&
  checkWord (r.get 19) dtb &&
  checkWord (r.get 22) (KA.sp - 0x110) &&
  checkWord (r.get 28) 0xffffffffffffffbf &&
  checkWord (r.get 29) 0xffffffffffffffc0 &&
  checkWord (r.get 30) 0xf4 &&
  checkWord (r.get 31) 0xffffffffffffff8f

theorem checkReturns_eq (r : RegMap) : checkReturns r = true ↔ returns r := by
  simp only [checkReturns, returns, Bool.and_eq_true, checkWord_eq, and_assoc]

def checkStack (stack : Bytes) : Bool :=
  (List.range 7).all fun i => checkWord (read stack (0x3ef0 + 8 * i) 8) (chosenWord i)

theorem checkStack_eq (stack : Bytes) (h : checkStack stack = true) : chosenStack stack = stack :=
  chosenStack_eq _ fun i hi => (checkWord_eq _ _).mp <|
    List.all_eq_true.mp h i (List.mem_range.mpr hi)

def checkChosen (s : State) : Option Memory :=
  match s.mem with
  | [] => none
  | span :: tail =>
    if checkWord span.base (KA.stackTop - 0x4000) && span.len == 0x3f28 && checkReturns s.regs &&
        checkStack span.bytes then some tail else none

def sharedMem (ro dt : Bytes) : Memory := (startMem (fun _ => 0) ro dt).tail

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem checkChosen_sound (cpu : CPU) (ro dt : Bytes) (s : State) (hg : bootGP s.regs)
    (h : checkChosen s = some (sharedMem ro dt)) :
    s.own (GF := GF) cpu ⊢ chosenResult cpu ro dt := by
  obtain ⟨r, mem⟩ := s
  cases mem with
  | nil => contradiction
  | cons span tail =>
    obtain ⟨base, n, stack⟩ := span
    simp only [checkChosen] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, checkReturns_eq] at hp
    obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hs⟩ := hp
    obtain rfl := Option.some.inj h
    unfold chosenResult
    iintro H
    iexists r, stack
    isplit
    · ipureintro
      exact ⟨hr,hg⟩
    rw [checkStack_eq stack hs, show startMem stack ro dt =
      ⟨(KA.stackTop - 0x4000), 0x3f28, stack⟩ :: sharedMem ro dt by rfl]
    iexact H

end M0.Early
