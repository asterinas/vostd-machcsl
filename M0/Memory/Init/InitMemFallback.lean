import M0.Memory.Init.InitMemData

/-! A concrete firmware overlay for the unsupported-console path.
Only the five handler instructions are installed here. The entry into
machine mode, return, and register effects require their own WP proofs. -/

namespace M0.Sbi
open MachCSL Iris Iris.BI Iris.ProofMode

def fallbackWords : List (BitVec 32) :=
  [0x34102573, 0x00450513, 0x34151073, 0xffe00513, 0x30200073]

def fallbackByte (i : Nat) : BitVec 8 :=
  nthByte (n := 4) (fallbackWords[i / 4]?.getD 0) (i % 4)

def withFallback (real : BootImage) : BootImage where
  byte p := if 0x80000000 ≤ p ∧ p < 0x80000014 then fallbackByte (p - 0x80000000)
    else real.byte p

theorem withFallback_preserves (real : BootImage) (p : Nat)
    (h : p < 0x80000000 ∨ 0x80000014 ≤ p) :
    (withFallback real).byte p = real.byte p :=
  ite_eq_right (by omega)

theorem withFallback_loaded (img : Image) (hfit : img.fits = true) {real : BootImage}
    (hl : img.Loaded real) : img.Loaded (withFallback real) := by
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfit
  intro s hs p lo hi
  have := (hfit s hs).1
  have hf : 0x80000014 ≤ M0.bootConfig.kernelFloor := by decide
  rw [withFallback_preserves real p (by omega)]
  exact hl s hs p lo hi

theorem withFallback_dtb (real : BootImage) (i : Nat) :
    (withFallback real).byte (dtb.toNat + i) = real.byte (dtb.toNat + i) :=
  withFallback_preserves real _ (Or.inr (Nat.le_trans (by decide) (Nat.le_add_right _ _)))

def fallbackPCs : List PAddr :=
  [0x80000000, 0x80000004, 0x80000008, 0x8000000c, 0x80000010]

private theorem handler_bytes :
    ∀ a ∈ codeBytes fallbackPCs, inRam a 1 ∧ 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000014 := by
  have h : (codeBytes fallbackPCs).all (fun a => decide
      (inRam a 1 ∧ 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000014)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private theorem handler_word (real : BootImage) (pc : PAddr) (w : BitVec 32)
    (hpc : pc ∈ fallbackPCs := by decide +kernel)
    (h : (List.range 4).all (fun j =>
      fallbackByte ((pc + BitVec.ofNat 64 j).toNat - 0x80000000) == nthByte (n := 4) w j) = true :=
      by decide +kernel) :
    (withFallback real).frozen (codeBytes fallbackPCs) ⊢@{IProp GF} imgBytes pc 4 w := by
  have hs : ∀ b ∈ BootImage.window pc 4, b ∈ codeBytes fallbackPCs :=
    fun _ hb => List.mem_flatMap.mpr ⟨pc, hpc, hb⟩
  apply BootImage.frozen_word _ _ _ _ hs
  intro j hj
  have hj' := List.mem_range.mpr hj
  have hmem := hs _ (List.mem_map.mpr ⟨j, hj', rfl⟩)
  have hr := (handler_bytes _ hmem).2
  simp only [withFallback, ite_eq_left hr]
  exact beq_iff_eq.mp (List.all_eq_true.mp h _ hj')

/-- Freeze the handler from actual memory once. All call sites may use
the resulting persistent instruction evidence. The remaining pool still
owns every byte outside this twenty-byte range that was free before. -/
theorem reserve_fallback (real : BootImage) (r : FreeRAM)
    (h : r.allows 0x80000000 20 = true := by decide +kernel) :
    (withFallback real).pool r.free ⊢@{IProp GF}
      |==> ((imgBytes 0x80000000 4 0x34102573 ∗ imgBytes 0x80000004 4 0x00450513 ∗
        imgBytes 0x80000008 4 0x34151073 ∗ imgBytes 0x8000000c 4 0xffe00513 ∗
        imgBytes 0x80000010 4 0x30200073) ∗
        (withFallback real).pool (r.takeRange 0x80000000 20).free) := by
  have hv : ∀ a ∈ codeBytes fallbackPCs, inRam a 1 ∧ r.free a.toNat := by
    intro a ha
    obtain ⟨hr, lo, hi⟩ := handler_bytes a ha
    exact ⟨hr, r.sound h _ lo hi⟩
  have hk : ∀ p, (r.takeRange 0x80000000 20).free p →
      r.free p ∧ ∀ a ∈ codeBytes fallbackPCs, a.toNat ≠ p := by
    rintro p ⟨hf, hd⟩
    change p < 0x80000000 ∨ 0x80000014 ≤ p at hd
    refine ⟨hf, ?_⟩
    intro a ha
    have := (handler_bytes a ha).2
    omega
  iintro H
  imod ((withFallback real).pool_freeze _ hv hk) $$ H with ⟨#Hcode, H⟩
  imodintro
  iframe H
  isplit
  · iapply handler_word real 0x80000000 0x34102573 $$ Hcode
  isplit
  · iapply handler_word real 0x80000004 0x00450513 $$ Hcode
  isplit
  · iapply handler_word real 0x80000008 0x34151073 $$ Hcode
  isplit
  · iapply handler_word real 0x8000000c 0xffe00513 $$ Hcode
  iapply handler_word real 0x80000010 0x30200073 $$ Hcode

end M0.Sbi
