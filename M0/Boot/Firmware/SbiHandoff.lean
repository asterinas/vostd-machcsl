import M0.Boot.FirstCall
import M0.Boot.Firmware.Sbi

/-! Firmware-enabled handoff. The original handoff leaves the reset trap
vector alone. A service instance installs its own direct-mode vector
before entering OSTD. All kernel-visible handoff fields are unchanged. -/

namespace M0.Sbi
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def install (f : RegFile) (vec : Addr) : RegFile := f.set .mtvec vec

theorem installed {f : RegFile} (h : HandoffReady f) (vec : Addr) :
    HandoffReady (install f vec) := by
  obtain ⟨hp, hc, hn, hpin, ha, hb, hsatp, ht, he, hm, hs, hpm⟩ := h
  exact ⟨hp, hc, hn, hpin, ha, hb, hsatp, ht, he, hm, hs, hpm⟩

def Extra (f : RegFile) : Prop :=
  f .mstatus = 0xa00000000#64 ∧ (f .medeleg).getLsbD 9 = false ∧ f .tcontrol = 0#64

instance (f : RegFile) : Decidable (Extra f) := by unfold Extra; infer_instance

noncomputable def check (img : Image) : Bool :=
  match img.handoff with
  | some f => decide (HandoffReady f ∧ Extra f)
  | none => false

theorem handoff (img : Image) (h : check img = true) :
    ∃ f, img.handoff = some f ∧ HandoffReady f ∧ Extra f := by
  unfold check at h
  cases hf : img.handoff with
  | none => simp [hf] at h
  | some f =>
    rw [hf] at h
    exact ⟨f, rfl, of_decide_eq_true h⟩

theorem extra_installed {f : RegFile} (h : Extra f) (vec : Addr) :
    Extra (install f vec) := ⟨h.1, h.2.1, h.2.2⟩

theorem ready {f : RegFile} (h : HandoffReady f) (hx : Extra f) : Ready (bootConfS f) := by
  obtain ⟨_, _, _, _, _, _, _, _, he, _, _, hpmp⟩ := h
  refine ⟨?_, he, hpmp, hx.2.1⟩
  change ecallMstatus (f .mstatus) = _
  rw [hx.1]
  decide +kernel

theorem firstArgs {f : RegFile} (h : HandoffReady f) : Args (firstRegs f) := by
  obtain ⟨hl, ha7, ha6, ha0⟩ := first_args h
  exact ⟨⟨hl, ha7, show (firstRegs f).get 3 = KA.cpuLocal from rfl⟩, ha6, by rw [ha0]; decide⟩

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def machineCells (cpu : CPU) (f : RegFile) : IProp GF :=
  mTrapCells cpu (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst)

theorem trap_ready_of_tcontrol (cpu : CPU) {f : RegFile} (ht : f .tcontrol = 0#64) :
    machineCells cpu f ⊢ trap (GF := GF) cpu (f .mtvec) := by
  unfold machineCells trap
  rw [ht]
  iintro H
  iexists (f .mcause), (f .mtval), (f .mtval2), (f .mtinst)
  iexact H

theorem trap_ready (cpu : CPU) {f : RegFile} (hx : Extra f) :
    machineCells cpu f ⊢ trap (GF := GF) cpu (f .mtvec) :=
  trap_ready_of_tcontrol cpu hx.2.2

end M0.Sbi
