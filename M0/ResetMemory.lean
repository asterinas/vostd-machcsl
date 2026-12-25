import M0.ResetRows
import M0.FdtBoot

/-! One physical boot image for both the 23-instruction reset program
and the SBI fallback. The reserved firmware region includes zero padding
up to the direct trap vector. All ELF and DTB addresses are preserved. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def size : Nat := 0x114

def byte (i : Nat) : BitVec 8 :=
  if i < 0x100 then nthByte (n := 4) (program[i / 4]?.getD 0) (i % 4)
  else Sbi.fallbackByte (i - 0x100)

def overlay (real : BootImage) : BootImage where
  byte p := if pc.toNat ≤ p ∧ p < pc.toNat + size then byte (p - pc.toNat)
    else real.byte p

theorem loaded (img : Image) (hfit : img.fits = true) {real : BootImage}
    (hl : img.Loaded real) : img.Loaded (overlay real) := by
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfit
  intro s hs p lo hi
  have := (hfit s hs).1
  have he : pc.toNat + size ≤ M0.bootConfig.kernelFloor := by decide
  have h : ¬ (pc.toNat ≤ p ∧ p < pc.toNat + size) := by omega
  simp only [overlay, ite_eq_right h]
  exact hl s hs p lo hi

theorem dtb_byte (real : BootImage) (i : Nat) :
    (overlay real).byte (dtb.toNat + i) = real.byte (dtb.toNat + i) := by
  have : pc.toNat + size ≤ dtb.toNat := by decide
  exact ite_eq_right (by omega)

def fits (a : Addr) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws =>
    ((List.range 4).all fun j =>
      let p := (a + BitVec.ofNat 64 j).toNat
      pc.toNat ≤ p && p < pc.toNat + size && byte (p - pc.toNat) == nthByte (n := 4) w j) &&
    fits (a + 4) ws

theorem fits_program : fits pc program = true := by decide +kernel

theorem fits_handler : fits vector Sbi.fallbackWords = true := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private theorem frozen_words (real : BootImage) (a : Addr) (ws : List (BitVec 32))
    (h : fits a ws = true) :
    (overlay real).frozen (BootImage.window pc size) ⊢@{IProp GF} words a ws := by
  induction ws generalizing a with
  | nil =>
    rw [words]
    iintro _
    iempintro
  | cons w ws ih =>
    simp only [fits, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      beq_iff_eq] at h
    rw [words]
    have hf := ih (a + 4) h.2
    have hw : (overlay real).frozen (BootImage.window pc size) ⊢@{IProp GF} imgBytes a 4 w := by
      refine BootImage.frozen_word _ _ _ _ ?_ ?_
      · intro b hb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        exact (BootImage.mem_window (by decide +kernel : inRam pc size)).mpr
          (h.1 j (List.mem_range.mp hj)).1
      intro j hj
      simp only [overlay, ite_eq_left (h.1 j hj).1]
      exact (h.1 j hj).2
    iintro #H
    isplit
    · iapply hw $$ H
    iapply hf $$ H

private theorem handler :
    words (GF := GF) vector Sbi.fallbackWords ⊢ Sbi.fallbackAt vector := by
  unfold Sbi.fallbackWords Sbi.fallbackAt
  simp only [words]
  iintro ⟨Ha, Hb, Hc, Hd, He, _⟩
  iframe Ha Hb Hc Hd He

/-- Freeze the program and handler from the same physical RAM used
by the linked kernel. The remaining bytes are returned to the caller. -/
theorem reserve (real : BootImage) (r : FreeRAM)
    (h : r.allows pc size = true := by decide +kernel) :
    (overlay real).pool r.free ⊢@{IProp GF}
      |==> (words pc program ∗ Sbi.fallbackAt vector ∗
        (overlay real).pool (r.takeRange pc size).free) := by
  have hmem (a : PAddr) := BootImage.mem_window (b := a) (by decide +kernel : inRam pc size)
  have hv : ∀ a ∈ BootImage.window pc size, inRam a 1 ∧ r.free a.toNat := by
    intro a ha
    obtain ⟨lo, hi⟩ := (hmem a).mp ha
    have hr : inRam pc size := by decide +kernel
    exact ⟨by unfold inRam at hr ⊢; omega, r.sound h _ lo hi⟩
  have hk : ∀ p, (r.takeRange pc size).free p →
      r.free p ∧ ∀ a ∈ BootImage.window pc size, a.toNat ≠ p := by
    rintro p ⟨hfree, hout⟩
    change p < pc.toNat ∨ pc.toNat + size ≤ p at hout
    refine ⟨hfree, ?_⟩
    intro a ha
    have := (hmem a).mp ha
    omega
  iintro H
  imod (overlay real).pool_freeze _ hv hk $$ H with ⟨#Hcode, H⟩
  imodintro
  iframe H
  isplit
  · iapply frozen_words real pc program fits_program $$ Hcode
  iapply handler
  iapply frozen_words real vector Sbi.fallbackWords fits_handler $$ Hcode

end M0.Reset
