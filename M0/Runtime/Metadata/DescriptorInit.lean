import M0.Runtime.Metadata.DescriptorRegion

/-! Invariant for the seven stores per descriptor. Offset 48 retains
its previous contents and offset 40 receives the all-ones sentinel.
The rounded padding is outside the write footprint. -/

namespace M0.Runtime.Metadata.Descriptor
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Blocks FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {a : PAddr} {i j : Nat} {m t u : Memory} {r : RegMap}


def value (j : Nat) : PAddr := if j = 5 then -1 else 0

def stepMem (a : PAddr) (i j : Nat) (m : Memory) :=
  if j = 6 then m else put (cell a i j) 8 (value j) m

def setWords (a : PAddr) (i : Nat) (m : Memory) : Nat → Memory
  | 0 => m
  | j+1 => stepMem a i j (setWords a i m j)

def Storage (b : BootConfig) (a : PAddr) (m : Memory) : Prop :=
  ∀ i, i < frameCount b.ram → ∀ j, j < 8 → j ≠ 6 → Has m (cell a i j) 8

structure Initialized (b : BootConfig) (a : PAddr) (m t : Memory) (count : Nat) : Prop
    extends Writes m t a (64 * count) where
  written : ∀ i, i < count → ∀ j, j < 8 → j ≠ 6 → Report.Word t (cell a i j) 8 (value j)
  untouched : ∀ i, i < frameCount b.ram → ∀ x, Report.Word m (cell a i 6) 8 x →
    Report.Word t (cell a i 6) 8 x

theorem setShape (a : PAddr) (i : Nat) (m : Memory) (j : Nat) :
    Shape m (setWords a i m j) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [setWords,stepMem]
    split
    · exact ih
    exact ih.trans (.put ..)

private theorem preserve (g : Region b a) (hi : i < frameCount b.ram)
    {k l : Nat} {x : PAddr} (hk : k < frameCount b.ram) (hl : l < 8)
    (word : Report.Word t (cell a k l) 8 x) (len : j ≤ 8) (sep : i ≠ k ∨ l = 6) :
    Report.Word (setWords a i t j) (cell a k l) 8 x := by
  induction j with
  | zero => exact word
  | succ j ih =>
    have prev := ih (by omega)
    rw [setWords,stepMem]
    split
    · exact prev
    exact other prev (g.different hi (by omega) hk hl (by omega)) _

private theorem result (g : Region b a) (hi : i < frameCount b.ram)
    (cells : Storage b a t) (len : j ≤ 8) :
    ∀ l, l < j → l ≠ 6 → Report.Word (setWords a i t j) (cell a i l) 8 (value l) := by
  induction j with
  | zero => intro l h; omega
  | succ j ih =>
    intro l hl diff
    rw [setWords,stepMem]
    split
    · exact ih (by omega) l (by omega) diff
    by_cases eq : l = j
    · subst l
      exact same ((setShape a i t j).has (cells i hi j (by omega) diff)) _
    exact other (ih (by omega) l (by omega) diff)
      (g.different hi (by omega) hi (by omega) (by omega)) _

private theorem stores (g : Region b a) (hi : i < frameCount b.ram) (t : Memory)
    (len : j ≤ 8) : Writes t (setWords a i t j) a (64 * (i+1)) := by
  induction j with
  | zero => exact .refl ..
  | succ j ih =>
    have prev := ih (by omega)
    rw [setWords,stepMem]
    split
    · exact prev
    have eq := g.offset hi (show j < 8 by omega)
    exact prev.trans ((Writes.store ..).widen (by omega) (by omega))

theorem Initialized.succ (h : Initialized b a m t i) (g : Region b a) (hi : i < frameCount b.ram)
    (cells : Storage b a m) : Initialized b a m (setWords a i t 8) (i+1) := by
  have live : Storage b a t := fun k hk l hl d => h.has (cells k hk l hl d)
  refine ⟨(h.toWrites.widen (Nat.le_refl _) (by omega)).trans (stores g hi t (by decide)),?_,?_⟩
  · intro k hk l hl d
    by_cases eq : k = i
    · subst k
      exact result g hi live (by decide) l hl d
    exact preserve g hi (by omega) hl (h.written k (by omega) l hl d) (by decide) (by omega)
  intro k hk x w
  exact preserve g hi hk (by decide) (h.untouched k hk x w) (by decide) (.inr rfl)

end M0.Runtime.Metadata.Descriptor
