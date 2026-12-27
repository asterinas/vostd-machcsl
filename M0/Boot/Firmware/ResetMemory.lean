import M0.Boot.Firmware.ResetPath
import M0.DeviceTree.Parser.FdtBoot

/-! One physical boot image for both the 23-instruction reset program
and the SBI fallback. The reserved firmware region includes zero padding
up to the direct trap vector. All ELF and DTB addresses are preserved. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def size : Nat := 0x114

def Args.byte (a : Args) (i : Nat) : BitVec 8 :=
  if i < 0x100 then nthByte (n := 4) (a.program[i / 4]?.getD 0) (i % 4)
  else Sbi.fallbackByte (i - 0x100)

def Args.overlay (a : Args) (real : BootImage) : BootImage where
  byte p := if pc.toNat ≤ p ∧ p < pc.toNat + size then a.byte (p - pc.toNat)
    else real.byte p

abbrev overlay := reference.overlay

theorem loaded (img : Image) (hfit : img.fits = true) {real : BootImage}
    (hl : img.Loaded real) : img.Loaded (overlay real) := by
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfit
  intro s hs p lo hi
  have := (hfit s hs).1
  have he : pc.toNat + size ≤ M0.bootConfig.kernelFloor := by decide
  have h : ¬ (pc.toNat ≤ p ∧ p < pc.toNat + size) := by omega
  simp only [overlay, Args.overlay, ite_eq_right h]
  exact hl s hs p lo hi

theorem dtb_byte (real : BootImage) (i : Nat) :
    (overlay real).byte (dtb.toNat + i) = real.byte (dtb.toNat + i) := by
  have : pc.toNat + size ≤ dtb.toNat := by decide
  exact ite_eq_right (by omega)

def Args.fits (args : Args) (a : Addr) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws =>
    ((List.range 4).all fun j =>
      let p := (a + BitVec.ofNat 64 j).toNat
      pc.toNat ≤ p && p < pc.toNat + size && args.byte (p - pc.toNat) == nthByte (n := 4) w j) &&
    Args.fits args (a + 4) ws

theorem fits_program : reference.fits pc program = true := by decide +kernel

theorem fits_handler : reference.fits vector Sbi.fallbackWords = true := by decide +kernel

def Args.Installed (args : Args) (real : BootImage) : Prop :=
  ∀ p, pc.toNat ≤ p ∧ p < pc.toNat + size → real.byte p = args.byte (p - pc.toNat)

theorem Args.installed (args : Args) (real : BootImage) : args.Installed (args.overlay real) :=
  fun _ h => ite_eq_left h

section
variable [platform : Board] [StubWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private theorem frozen_words (args : Args) (real : BootImage)
    (loaded : args.Installed real) (a : Addr) (ws : List (BitVec 32))
    (h : args.fits a ws = true) :
    real.frozen (BootImage.window pc size) ⊢@{IProp GF} words a ws := by
  induction ws generalizing a with
  | nil =>
    rw [words]
    iintro _
    iempintro
  | cons w ws ih =>
    simp only [Args.fits, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      beq_iff_eq] at h
    rw [words]
    have hf := ih (a + 4) h.2
    have hw : real.frozen (BootImage.window pc size) ⊢@{IProp GF} imgBytes a 4 w := by
      refine BootImage.frozen_word _ _ _ _ ?_ ?_
      · intro b hb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
        exact (BootImage.mem_window (StubWindow.ram (by decide +kernel) : inRam pc size)).mpr
          (h.1 j (List.mem_range.mp hj)).1
      intro j hj
      rw [loaded _ (h.1 j hj).1]
      exact (h.1 j hj).2
    iintro #H
    isplit
    · iapply hw $$ H
    iapply hf $$ H

/-- Freeze the program and handler from the same physical RAM used
by the linked kernel. The remaining bytes are returned to the caller. -/
theorem Args.reserve (args : Args) (real : BootImage) (r : FreeRAM)
    (loaded : args.Installed real) (hp : args.fits pc args.program = true)
    (hs : args.fits vector Sbi.fallbackWords = true)
    (h : r.allows pc size = true := by decide +kernel) :
    real.pool r.free ⊢@{IProp GF}
      |==> (words pc args.program ∗ words vector Sbi.fallbackWords ∗
        real.pool (r.takeRange pc size).free) := by
  have hmem (a : PAddr) := BootImage.mem_window (b := a) (StubWindow.ram (by decide +kernel) : inRam pc size)
  have hv : ∀ a ∈ BootImage.window pc size, inRam a 1 ∧ r.free a.toNat := by
    intro a ha
    obtain ⟨lo, hi⟩ := (hmem a).mp ha
    have hr : inRam pc size := StubWindow.ram (by decide +kernel)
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
  imod real.pool_freeze _ hv hk $$ H with ⟨#Hcode, H⟩
  imodintro
  iframe H
  isplitl []
  · iapply frozen_words args real loaded pc args.program hp $$ Hcode
  iapply frozen_words args real loaded vector Sbi.fallbackWords hs $$ Hcode

end

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem handler [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] :
    words (GF := GF) vector Sbi.fallbackWords ⊢ Sbi.fallbackAt vector := by
  unfold Sbi.fallbackWords Sbi.fallbackAt
  simp only [words]
  iintro ⟨Ha, Hb, Hc, Hd, He, _⟩
  iframe Ha Hb Hc Hd He

theorem reserve (real : BootImage) (r : FreeRAM)
    (h : r.allows pc size = true := by decide +kernel) :
    (overlay real).pool r.free ⊢@{IProp GF}
      |==> (words pc program ∗ Sbi.fallbackAt vector ∗
        (overlay real).pool (r.takeRange pc size).free) := by
  iintro H
  imod reference.reserve (overlay real) r (reference.installed real) fits_program fits_handler h $$
    H with ⟨Hprog, Hhandler, H⟩
  imodintro
  iframe Hprog H
  iapply handler $$ Hhandler

end M0.Reset
