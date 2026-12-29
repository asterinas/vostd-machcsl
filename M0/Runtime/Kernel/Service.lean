import M0.Runtime.Kernel.Entry

/-! A concrete SBI implementation for an arbitrary aligned machine vector.
Its twenty bytes can be installed without a reset program. -/
namespace M0.Sbi
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def InstalledAt (real : BootImage) (vec : PAddr) : Prop :=
  ∀ p, vec.toNat ≤ p ∧ p < vec.toNat + 20 → real.byte p = fallbackByte (p - vec.toNat)

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- Freeze a single word in the installed trap handler. -/
private theorem installedWord {real : BootImage} {vec : PAddr}
    (ram : inRam vec 20) (installed : InstalledAt real vec)
    (off : Nat) (word : BitVec 32) (endWord : off + 4 ≤ 20 := by decide)
    (bytes : ∀ j : Fin 4, fallbackByte (off+j.val) = nthByte (n := 4) word j.val := by decide +kernel) :
    real.frozen (BootImage.window vec 20) ⊢@{IProp GF} imgBytes (vec + BitVec.ofNat 64 off) 4 word := by
  have offEq := (BootImage.ram_offset ram off (by omega)).2
  have sub := platform.compatible.toValid.bank.subrange ram off 4 (by omega) endWord
  apply BootImage.frozen_word
  · intro b hb
    have := (BootImage.mem_window sub).mp hb
    exact (BootImage.mem_window ram).mpr (by omega)
  intro j hj
  rw [(BootImage.ram_offset sub j hj).2,offEq,installed _ (by omega),
    show vec.toNat + off + j - vec.toNat = off + j by omega]
  exact bytes ⟨j,hj⟩

/-- The proof owns only the code it obtains from the initial memory.
The kernel keeps every remaining byte at or above its entry address. -/
theorem reserveService {real : BootImage} {vec : PAddr}
    (ram : inRam vec 20) (low : vec.toNat + 20 ≤ Bare.entryPC.toNat)
    (free : afterBss.allows vec 20 = true) (installed : InstalledAt real vec) :
    real.pool afterBss.free ⊢@{IProp GF}
      |==> (fallbackAt vec ∗ real.pool Runtime.Input.kernelRAM.free) := by
  have take : ∀ a ∈ BootImage.window vec 20, inRam a 1 ∧ afterBss.free a.toNat := by
    intro a ha
    obtain ⟨lo,hi⟩ := (BootImage.mem_window ram).mp ha
    exact ⟨by unfold inRam at ram ⊢; omega,afterBss.sound free _ lo hi⟩
  have keep : ∀ p, Runtime.Input.kernelRAM.free p →
      afterBss.free p ∧ ∀ a ∈ BootImage.window vec 20, a.toNat ≠ p := by
    rintro p ⟨old,out⟩
    change p < 0 ∨ 0 + Bare.entryPC.toNat ≤ p at out
    refine ⟨old,?_⟩
    intro a ha
    have := (BootImage.mem_window ram).mp ha
    omega
  iintro H
  imod real.pool_freeze _ take keep $$ H with ⟨#Hcode,H⟩
  imodintro
  iframe H
  unfold fallbackAt
  rw [BitVec.add_assoc vec 4 4,BitVec.add_assoc vec (4+4) 4,BitVec.add_assoc vec (4+4+4) 4]
  rw [show (4+4+4+4 : PAddr) = 16#64 from rfl, show (4+4+4 : PAddr) = 12#64 from rfl,
    show (4+4 : PAddr) = 8#64 from rfl]
  isplit
  · have w := installedWord (GF := GF) ram installed 0 0x34102573
    rw [BitVec.add_zero] at w
    iapply w $$ Hcode
  isplit
  · iapply installedWord ram installed 4 0x00450513 $$ Hcode
  isplit
  · iapply installedWord ram installed 8 0x34151073 $$ Hcode
  isplit
  · iapply installedWord ram installed 12 0xffe00513 $$ Hcode
  iapply installedWord ram installed 16 0x30200073 $$ Hcode

end M0.Sbi
