import M0.Runtime.Kspace.Table.Boot.Install.Series.Span

/-! A nonzero index rules out every larger size. The next call
therefore requests the same width up to the end of this interval. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

theorem Span.index (h : Span l pa va n) (size : i ≤ length l va n) :
    start l (pos l va i) = (start l va + i) % 512 := by
  obtain ⟨_,b,_⟩ := h.addrs size
  rw [start,start,b,Nat.add_mul_div_right _ _ (units l).1,Nat.mod_add_mod]

theorem Span.inside (h : Span l pa va n) (more : i < length l va n) :
    start l (pos l va i) = start l va + i ∧ start l va + i < 512 := by
  have room := (extent (i := i+1) more).2
  have lt : start l va + i < 512 := by omega
  exact ⟨(h.index (Nat.le_of_lt more)).trans (Nat.mod_eq_of_lt lt),lt⟩

theorem Span.positive (h : Span l pa va n) (more : i < length l va n) : left l n i ≠ 0 := by
  have a := (Page.fits_iff.mp (h.fitAt more)).1
  intro eq
  rw [eq] at a
  exact Nat.not_le_of_gt (units l).1 a

private theorem maximal {w : Page} (le : l.width ≤ w.width)
    (aligned : va.toNat % w.width = 0) (nonzero : start l va ≠ 0) : w = l := by
  unfold start at nonzero
  cases l with
  | base =>
    cases w with
    | base => rfl
    | large g => cases g <;> simp [Page.width,Cursor.Dfs.Start.Depth.width,Cursor.Dfs.Start.Depth.bits] at * <;> omega
  | large d =>
    cases w with
    | base => cases d <;> simp [Page.width,Cursor.Dfs.Start.Depth.width,Cursor.Dfs.Start.Depth.bits] at *
    | large g =>
      cases d <;> cases g <;> first
        | rfl
        | simp [Page.width,Cursor.Dfs.Start.Depth.width,Cursor.Dfs.Start.Depth.bits] at * <;> omega

theorem Span.selected (h : Span l pa va n) (more : i < length l va n) :
    largest (pos l pa i) (pos l va i) (left l n i) = l := by
  by_cases first : i = 0
  · subst i
    rw [(zero l pa).1,(zero l va).1,(zero l n).2]
    exact h.first
  have range := h.rangeAt (Nat.le_of_lt more)
  have fit := largest_fits (range.base (h.positive more))
  apply maximal (largest_maximal (h.fitAt more)) (Page.fits_iff.mp fit).2.2
  rw [(h.inside more).1]
  omega

theorem Span.last (h : Span l pa va n) :
    let k := length l va n
    (left l n k).toNat < l.width ∨ start l va + k = 512 := by
  have endAt := (h.addrs (i := length l va n) (Nat.le_refl _)).2.2
  have room := (extent (i := length l va n) (Nat.le_refl _)).2
  dsimp only
  by_cases lt : (left l n (length l va n)).toNat < l.width
  · exact .inl lt
  have another : length l va n + 1 ≤ n.toNat / l.width := by
    rw [Nat.le_div_iff_mul_le (units l).1,Nat.add_mul,Nat.one_mul]
    omega
  unfold length at *
  omega

end M0.Runtime.Kspace.Table.Boot.Install.Series
