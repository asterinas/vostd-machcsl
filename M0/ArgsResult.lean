import M0.ArgsRoute

/-! The caller observes the boot command line length and the discriminant
of the optional initramfs. The tail of the old chosen record is no longer
live. Do not impose a value on those stack bytes. -/

namespace M0.Args

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Early

set_option maxHeartbeats 2200000

def entryRegs (r : RegMap) : RegMap :=
  let r := ((r.set 2 0xffffffff80241e70).set 8 0xffffffff8028c540).set 9 0xffffffff8028f5b0
  ((r.set 18 0xffffffff80244e80).set 19 0x87e00000).set 22 0xffffffff80244ef0

theorem entryRegs_eq (r : RegMap) (h : Early.returns r) : entryRegs r = r := by
  obtain ⟨_, hp, _, _, _, hs, ht, _, _, _, _, _, _, _, _, h18, h19, h22, _⟩ := h
  simp only [entryRegs, set_known r _ _ hp, set_known r _ _ hs, set_known r _ _ ht,
    set_known r _ _ h18, set_known r _ _ h19, set_known r _ _ h22]

def returned (r : RegMap) : Prop :=
  r.get 1 = returnPC ∧
  r.get 2 = 0xffffffff80241e70 ∧
  r.get 8 = 0xffffffff8028c540 ∧
  r.get 9 = 0xffffffff8028f5b0 ∧
  r.get 18 = 0xffffffff80244e80 ∧
  r.get 19 = 0x87e00000 ∧
  r.get 20 = 0 ∧
  r.get 21 = 1 ∧
  r.get 22 = 0xffffffff80244ef0

def checked (r : RegMap) : Bool :=
  checkWord (r.get 1) returnPC &&
  checkWord (r.get 2) 0xffffffff80241e70 &&
  checkWord (r.get 8) 0xffffffff8028c540 &&
  checkWord (r.get 9) 0xffffffff8028f5b0 &&
  checkWord (r.get 18) 0xffffffff80244e80 &&
  checkWord (r.get 19) 0x87e00000 &&
  checkWord (r.get 20) 0 &&
  checkWord (r.get 21) 1 &&
  checkWord (r.get 22) 0xffffffff80244ef0

theorem checked_eq (r : RegMap) : checked r = true ↔ returned r := by
  simp only [checked, returned, Bool.and_eq_true, checkWord_eq, and_assoc]

def observeArgs (s : State) : Option Memory :=
  match s.mem with
  | [] => none
  | span :: tail =>
    if checkWord span.base 0x80241000 && span.len == 0x3f28 && checked s.regs &&
        checkWord (read span.bytes 0x3ef0 8) 0 then some tail else none

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (stack : Bytes), ⌜returned r ∧ read stack 0x3ef0 8 = 0⌝ ∗
    State.own cpu ⟨r, startMem stack ro dt⟩

theorem observeArgs_sound (cpu : CPU) (ro dt : Bytes) (s : State)
    (h : observeArgs s = some (sharedMem ro dt)) :
    s.own (GF := GF) cpu ⊢ result cpu ro dt := by
  obtain ⟨r, mem⟩ := s
  cases mem with
  | nil => contradiction
  | cons span tail =>
    obtain ⟨base, n, stack⟩ := span
    simp only [observeArgs] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, checked_eq] at hp
    obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hs⟩ := hp
    obtain rfl := Option.some.inj h
    unfold result
    iintro H
    iexists r, stack
    isplit
    · ipureintro
      exact ⟨hr, hs⟩
    rw [show startMem stack ro dt = ⟨0x80241000, 0x3f28, stack⟩ :: sharedMem ro dt by rfl]
    iexact H

end M0.Args
