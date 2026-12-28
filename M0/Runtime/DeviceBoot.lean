import M0.Runtime.Selection
import M0.Runtime.Verification

/-! End-to-end entry points for a raw DTB and a checked ELF. All per-boot
conditions are executable. A missing input, unsupported path or exhausted
search budget yields none and supplies no execution theorem. -/
namespace M0.Runtime
open MachCSL Iris

variable [platform : Board]

def checkDevice (img : Image) (dt : File) (pa : PAddr) (fw hid budget : Nat) :
    Option (Nat × Nat) :=
  (selectHart machine dt pa fw hid).bind fun s =>
    if img.fits s.input.config = true ∧ Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor ∧
        pa.toNat + 40 ≤ 2^39 then s.input.checkBoot s.index img budget
    else none

def checkStub (img : Image) (dt : File) (fw : Nat) (a : Reset.Args) (budget : Nat) :=
  if a.fits Reset.pc a.program = true ∧ a.fits Reset.vector Sbi.fallbackWords = true then
    checkDevice img dt a.blob fw a.hid.toNat budget
  else none

variable {img : Image} {dt : File} {pa : PAddr} {fw hid budget blocks distinct : Nat}

private theorem selected
    (h : checkDevice img dt pa fw hid budget = some (blocks,distinct)) :
    ∃ s : Selection machine dt pa fw hid,
      img.fits s.input.config = true ∧ Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor ∧
      pa.toNat + 40 ≤ 2^39 ∧ s.input.checkBoot s.index img budget = some (blocks,distinct) := by
  unfold checkDevice at h
  cases sel : selectHart machine dt pa fw hid with
  | none => simp [sel] at h
  | some s =>
    simp only [sel, Option.bind_some] at h
    split at h
    · rename_i valid
      exact ⟨s, valid.1, valid.2.1, valid.2.2, h⟩
    contradiction

variable [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem fromDevice (linked : Linked img)
    (h : checkDevice img dt pa fw hid budget = some (blocks,distinct)) :
    ∃ s : Selection machine dt pa fw hid,
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img blocks) ∧
      s.input.Result s.index img blocks distinct := by
  obtain ⟨s, fits, reserved, mapped, check⟩ := selected h
  exact ⟨s, s.input.supervisorFormat s.index linked fits reserved mapped check⟩

theorem fromStub {a : Reset.Args} (linked : Linked img)
    (h : checkStub img dt fw a budget = some (blocks,distinct)) :
    ∃ s : Selection machine dt a.blob fw a.hid.toNat,
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img blocks) ∧
      s.input.Result s.index img blocks distinct := by
  unfold checkStub at h
  split at h
  · rename_i code
    obtain ⟨s, fits, reserved, _, check⟩ := selected h
    have id : a.hid = bootHid (s.input.hart s.index) := by
      unfold bootHid
      rw [s.selected]
      simp
    have args : s.input.Stub s.index a := ⟨id, rfl, reserved, code.1, code.2⟩
    exact ⟨s, s.input.bootFormat s.index a args linked fits check⟩
  contradiction

end M0.Runtime
