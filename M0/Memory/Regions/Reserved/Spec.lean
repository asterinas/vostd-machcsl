import M0.Memory.Regions.DramPath

/-! Sparse checkpoints for long FDT searches. A checkpoint supplies only
values rechecked at the preceding cut. All other registers and stack
bytes stay universally quantified in the next execution certificate. -/
namespace M0.Regions.Reserved
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Point where
  pc : Addr
  stack : Sample
  regs : List (Reg × Addr)
  emptySlot : Bool

def update (r : RegMap) : List (Reg × Addr) → RegMap
  | [] => r
  | (i, v) :: tail => update (r.set i v) tail

def known (r : RegMap) (regs : List (Reg × Addr)) : Bool :=
  regs.all fun (i, v) => i != 0 && checkWord (r.get i) v

theorem update_eq (r : RegMap) (regs : List (Reg × Addr)) (h : known r regs = true) :
    update r regs = r := by
  induction regs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i, v⟩ := p
    simp only [known, List.all_cons, Bool.and_eq_true, checkWord_eq, bne_iff_ne] at h
    rw [update, set_known r i v h.1.2 h.1.1]
    exact ih h.2

def work (lo gap ro dt : Bytes) : Memory :=
  ⟨deep, 0x6d18, lo⟩ :: ⟨Search.gapPA, 0xf0, gap⟩ :: sharedMem ro dt

def Point.matchesAt (p : Point) (r : RegMap) (lo gap : Bytes) : Bool :=
  known r p.regs && p.stack.matchesBytes lo && checkWord (read lo 0x6d10 8) dtb &&
    checkWord (read gap 0 8) 1 && (!p.emptySlot || checkWord (read gap 0x40 8) 0)

/-- Recursive calls may write the discriminant long before the outer
lookup returns. Carry the checked value across all intervening cuts. -/
def Point.gapBytes (p : Point) (gap : Bytes) :=
  let xs := write gap 0 8 1
  if p.emptySlot then write xs 0x40 8 0 else xs

def Point.seed (p : Point) (r : RegMap) (lo gap ro dt : Bytes) : State :=
  ⟨update r p.regs, work (p.stack.overlay (write lo 0x6d10 8 dtb)) (p.gapBytes gap) ro dt⟩

theorem Point.seed_eq (p : Point) (r : RegMap) (lo gap ro dt : Bytes)
    (h : p.matchesAt r lo gap = true) :
    p.seed r lo gap ro dt = ⟨r, work lo gap ro dt⟩ := by
  simp only [matchesAt, Bool.and_eq_true, checkWord_eq] at h
  obtain ⟨⟨⟨⟨hr, hs⟩, hl⟩, hg⟩, he⟩ := h
  rw [seed, update_eq _ _ hr, Dram.unchanged _ hl, Sample.overlay_eq _ _ hs,
    gapBytes, Dram.unchanged _ hg]
  cases hh : p.emptySlot with
  | false => rfl
  | true =>
    rw [hh, Bool.not_true, Bool.false_or, checkWord_eq] at he
    simp only [ite_true, Dram.unchanged _ he]

def Point.inspect (p : Point) (s : State) : Option Memory :=
  match s.mem with
  | a :: b :: tail =>
    if checkWord a.base deep && a.len == 0x6d18 && checkWord b.base Search.gapPA && b.len == 0xf0 &&
        p.matchesAt s.regs a.bytes b.bytes
    then some tail else none
  | _ => none

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def Point.own (p : Point) (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo gap : Bytes), ⌜p.matchesAt r lo gap = true ∧ bootGP r⌝ ∗
    State.own cpu ⟨r, work lo gap ro dt⟩

theorem Point.sound (p : Point) (cpu : CPU) (ro dt : Bytes) (s : State) (hg : bootGP s.regs)
    (h : p.inspect s = some (sharedMem ro dt)) :
    s.own (GF := GF) cpu ⊢ p.own cpu ro dt := by
  obtain ⟨r, spans⟩ := s
  match spans with
  | ⟨a, n, lo⟩ :: ⟨b, m, gap⟩ :: tail =>
    simp only [inspect] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hret⟩ := hp
    obtain rfl := Option.some.inj h
    unfold own
    iintro H
    iexists r, lo, gap
    isplit
    · ipureintro; exact ⟨hret, hg⟩
    unfold work
    iexact H
  | [] | [_] => contradiction

end M0.Regions.Reserved
