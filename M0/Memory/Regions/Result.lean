import M0.Memory.Regions.Route
import M0.Memory.Regions.Stack

/-! The memory node's reg property occupies 16 bytes in the DTB.
Its iterator uses two address cells and two size cells. No access to
the output array or the caller's saved registers is permitted here. -/
namespace M0.Regions.Search
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

def gapPA := phys destination + 0x3000

def work (lo gap src ro dt : Bytes) : Memory :=
  ⟨deep, 0x6d18, lo⟩ :: ⟨gapPA, 0xf0, gap⟩ :: ⟨phys source, 0x3000, src⟩ :: sharedMem ro dt

def inputs (r : RegMap) : RegMap :=
  let r := ((r.set 2 frameSP).set 8 dtb).set 9 (KA.sp - 0x3148)
  let r := ((r.set 19 dtb).set 20 0x3000).set 22 (frameSP + 0x3020)
  r.set 24 destination

theorem inputs_eq (r : RegMap) (xs : Bytes) (hr : ready r) :
    inputs (finished (frameRegs r) xs) = finished (frameRegs r) xs := by
  let q := finished (frameRegs r) xs
  obtain ⟨_, _, _, _, h10, h11, _, h19, _⟩ := hr
  have h8 : q.get 8 = dtb := h11
  have h9 : q.get 9 = KA.sp - 0x3148 := h10
  have hs : q.get 19 = dtb := h19
  change inputs q = q
  simp only [inputs, set_known q 2 frameSP rfl, set_known q _ _ h8, set_known q _ _ h9,
    set_known q _ _ hs, set_known q 20 0x3000 rfl, set_known q 22 (frameSP + 0x3020) rfl,
    set_known q 24 destination rfl]

def iterator (r : RegMap) (gap : Bytes) : Prop :=
  r.get 1 = iteratorPC ∧
  r.get 2 = frameSP ∧
  r.get 8 = dtb ∧
  r.get 9 = (KA.sp - 0x3148) ∧
  r.get 18 = KA.deviceTree ∧
  r.get 19 = dtb ∧
  r.get 20 = (destination + 0x3000) ∧
  r.get 21 = (KA.deviceTree - 0x20) ∧
  r.get 22 = (frameSP + 0x3020) ∧
  r.get 24 = destination ∧
  r.get 25 = 2 ∧
  read gap 0 8 = 0 ∧
  read gap 8 8 = (Rust.dtbVA + 0x220) ∧
  read gap 16 8 = 16 ∧
  read gap 24 8 = 2 ∧
  read gap 32 8 = 2

def checkIterator (r : RegMap) (gap : Bytes) : Bool :=
  checkWord (r.get 1) iteratorPC &&
  checkWord (r.get 2) frameSP &&
  checkWord (r.get 8) dtb &&
  checkWord (r.get 9) (KA.sp - 0x3148) &&
  checkWord (r.get 18) KA.deviceTree &&
  checkWord (r.get 19) dtb &&
  checkWord (r.get 20) (destination + 0x3000) &&
  checkWord (r.get 21) (KA.deviceTree - 0x20) &&
  checkWord (r.get 22) (frameSP + 0x3020) &&
  checkWord (r.get 24) destination &&
  checkWord (r.get 25) 2 &&
  checkWord (read gap 0 8) 0 &&
  checkWord (read gap 8 8) (Rust.dtbVA + 0x220) &&
  checkWord (read gap 16 8) 16 &&
  checkWord (read gap 24 8) 2 &&
  checkWord (read gap 32 8) 2

theorem iterator_iff (r : RegMap) (gap : Bytes) :
    checkIterator r gap = true ↔ iterator r gap := by
  simp only [checkIterator, iterator, Bool.and_eq_true, checkWord_eq, and_assoc]

def observeIterator (s : State) : Option Memory :=
  match s.mem with
  | a :: b :: c :: tail =>
    if checkWord a.base deep && a.len == 0x6d18 && checkWord b.base gapPA && b.len == 0xf0 &&
        checkWord c.base (phys source) && c.len == 0x3000 && checkIterator s.regs b.bytes &&
        checkWord (read a.bytes 0x6d10 8) dtb
    then some tail else none
  | _ => none

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo gap src : Bytes), ⌜(iterator r gap ∧ read lo 0x6d10 8 = dtb) ∧ bootGP r⌝ ∗ State.own cpu ⟨r, work lo gap src ro dt⟩

theorem observe_sound (cpu : CPU) (ro dt : Bytes) (s : State) (hg : bootGP s.regs)
    (h : observeIterator s = some (sharedMem ro dt)) :
    s.own (GF := GF) cpu ⊢ result cpu ro dt := by
  obtain ⟨r, mem⟩ := s
  match mem with
  | ⟨a, n, lo⟩ :: ⟨b, m, gap⟩ :: ⟨c, k, src⟩ :: tail =>
    simp only [observeIterator] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, iterator_iff] at hp
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hret⟩, hslot⟩ := hp
    obtain rfl := Option.some.inj h
    unfold result
    iintro H
    iexists r, lo, gap, src
    isplit
    · ipureintro; exact ⟨⟨hret, hslot⟩, hg⟩
    unfold work
    iexact H
  | [] | [_] | [_, _] => contradiction

end M0.Regions.Search
