import M0.DeviceTree.Arguments.ArgsCertificate

/-! The next two calls after Fdt::chosen. The observed empty command
line and absent initramfs are properties of this DTB sample. The
certificate leaves the read-only regions and the global Fdt untouched. -/

namespace M0.Args

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Early

set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem fromStack (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (r : RegMap) (stack ro dt : Bytes) (hr : Early.returns r ∧ bootGP r) (hi : inputOK ro dt = true) :
    Mapped.path (GF := GF) cpu c chosenReturn
      (State.own cpu ⟨r, startMem (chosenStack stack) ro dt⟩)
      (chosenRows ++ extraRows) returnPC (result cpu ro dt) := by
  have ht := certificate r stack ro dt
  obtain ⟨hr1, hd⟩ := project_eq ro dt hi
  rw [hr1, hd, entryRegs_eq r hr.1] at ht
  exact path_subset (observe_boot cpu hc ht hr.2
    (keeps_replay (table := table) (by decide +kernel) indices)
    (observeArgs_sound cpu ro dt)) covered

theorem path (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (ro dt : Bytes) (hi : inputOK ro dt = true) :
    Mapped.path (GF := GF) cpu c chosenReturn (chosenResult cpu ro dt)
      (chosenRows ++ extraRows) returnPC (result cpu ro dt) := by
  intro img h
  unfold chosenResult
  iintro ⟨Hw, Hc, Hclk, Hp, HT, ⟨%r, %stack, %hr, Hs⟩, HΦ⟩
  iapply (fromStack cpu hc r stack ro dt hr hi img h)
  iframe Hw Hc Hclk Hp HT Hs HΦ

end M0.Args
