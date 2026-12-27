import M0.Boot.Firmware.ResetSeed
import Batteries.Tactic.OpenPrivate

/-! The Sail boot requirements initialize a0 and a1. Firmware installs
their final values before entering the kernel. The remaining integer
registers pass through the board and ISA reset unchanged. -/

namespace M0.Runtime
open MachCSL LeanRV64D LeanRV64D.Functions Sail
open Sail.ArchSem (InstructionEffect)

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536
set_option Elab.async false

variable [platform : Board]

private theorem board_gprs (hid : BitVec 64) (f : BootRegs) :
    BootFin (fun _ g => hartGprs g = hartGprs f) (boardInit hid) f := by
  unfold boardInit
  boot_peel
  exact bootFin_pure _ _ _ rfl

-- Keep the per-CSR frame hypotheses from the reset proof until all
-- 31 integer registers have been projected. Its bootPost abstraction
-- deliberately discards these values.
open private bootFin_validate reset_misa_steps bootFin_set bootFin_misaBits
  bootFin_mstatus bootFin_menvcfg bootFin_mseccfg bootFin_mideleg bootFin_medeleg
  bootFin_mie bootFin_mip reset_stateen_steps bootFin_mstateen0 bootFin_hstateen0
  bootFin_sstateen0 bootFin_reset_triggers from MachCSL.BootInitModel

open Lean Meta Elab Tactic in
local elab "boot_to_stateen" : tactic => do
  let cx : BootPeel.Ctx := { seals := #[(``LeanRV64D.Functions.reset_pmp,``MachCSL.bootFin_reset_pmp),
    (``LeanRV64D.Functions.reset_stateen,``reset_stateen_steps)] }
  let mut g ← getMainGoal
  for _ in [0:cx.limit] do
    let stop ← g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      let m ← BootPeel.hnfHead cx tgt.getAppArgs[2]!
      if m.isAppOf ``Sail.ArchSem.FreeM.bind then
        let x ← BootPeel.hnfHead cx m.getAppArgs[m.getAppNumArgs - 2]!
        return x.isAppOf ``LeanRV64D.Functions.reset_stateen
      return false
    if stop then return ← replaceMainGoal [g]
    let some [g'] ← BootPeel.step cx g | throwError "expected reset_stateen"
    g := g'
  throwError "step limit reached"

private theorem model_gprs (hid : BitVec 64) (initial f : BootRegs)
    (hb : bootBoardOk hid initial f) :
    BootFin (fun _ g => hartGprs g = hartGprs f) (init_model "") f := by
  obtain ⟨hmisa, hmstat, hmsec, hmenv, hhtif, hpma, hpcr, hmhid, hmie, hmdl, hsenv, hsse, hhenv, hhstatus, hwritten, htrig, htc, hmdeleg⟩ := hb
  unfold init_model
  apply bootFin_seq _ _ _ _ _ (bootFin_validate f hpma)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [reset, reset_sys, reset_misa_steps, bind_assoc]
  have hassert : ∀ msg, LeanRV64D.sail_assert true msg = pure () := fun _ => rfl
  simp only [hassert, pure_bind]
  apply bootFin_step _ _ _ _ _ _ (bootFin_set _ .hart_state (.HART_ACTIVE ()))
  apply bootFin_step _ _ _ _ _ _ (bootFin_set _ .cur_privilege .Machine)
  apply bootFin_seq _ _ _ _ _ (bootFin_misaBits _ ?hm)
  case hm => boot_lk; rfl
  rintro _ _ ⟨hframe, hbits⟩
  simp only [update_csrs_for_misa, bind_assoc]
  apply bootFin_seq _ _ _ _ _ (bootFin_mstatus _ ?hi ?hi₂)
  case hi => boot_lk; rfl
  case hi₂ => boot_lk; rfl
  rintro _ _ ⟨hframemstatus, h_mstatus⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_menvcfg _ ?hi ?hi₂)
  case hi => boot_lk; rfl
  case hi₂ => boot_lk; rfl
  rintro _ _ ⟨hframemenvcfg, h_menvcfg⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_mseccfg _ ?hi ?hi₂)
  case hi => boot_lk; rfl
  case hi₂ => boot_lk; rfl
  rintro _ _ ⟨hframemseccfg, h_mseccfg⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_mideleg _ ?hi)
  case hi => boot_lk; rfl
  rintro _ _ ⟨hframemideleg, h_mideleg⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_medeleg _ ?hi)
  case hi => boot_lk; rfl
  rintro _ _ ⟨hframemedeleg, h_medeleg⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_mie _ ?hi)
  case hi => boot_lk; rfl
  rintro _ _ ⟨hframemie, h_mie⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_mip _ ?hi ?he ?hh)
  case hi => boot_lk; rfl
  case he => boot_lk; rfl
  case hh => boot_lk; rfl
  rintro _ _ hframemip
  boot_to_stateen
  rw [reset_stateen_steps]
  simp only [bind_assoc]
  apply bootFin_seq _ _ _ _ _ (bootFin_mstateen0 _ ?hi0)
  case hi0 => boot_lk; rfl
  rintro _ _ ⟨hframemstateen0, h_mstateen0⟩
  apply bootFin_seq _ _ _ _ _ (bootFin_hstateen0 _ ?hi0 ?hi1)
  case hi0 => boot_lk; rfl
  case hi1 => boot_lk; rfl
  rintro _ _ hframehstateen0
  apply bootFin_seq _ _ _ _ _ (bootFin_sstateen0 _ ?hi0 ?hi1 ?hi2 ?hi3)
  case hi0 => boot_lk; rfl
  case hi1 => boot_lk; rfl
  case hi2 => boot_lk; rfl
  case hi3 => boot_lk; rfl
  rintro _ _ ⟨hframesstateen0, h_sstateen0⟩
  boot_peel [bootFin_reset_triggers]
  refine bootFin_pure _ _ _ ?_
  simp only [hartGprs, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals boot_lk; rfl

omit platform in
private theorem outcome {X : Type} {m : SailM X} {Q : X → BootRegs → Prop}
    {f g : BootRegs} {x : X} (c : BootFin Q m f)
    (h : bootRun m f = some (x,g)) : Q x g := by
  obtain ⟨y,t,he,hq⟩ := c
  rw [h] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact hq

/-- The positions of x10 and x11 in the x1..x31 list. -/
def withBootArgs (xs : List (BitVec 64)) (x y : BitVec 64) :=
  (xs.set 9 x).set 10 y

omit platform in
private theorem firmware_gprs (f : BootRegs) :
    BootFin (fun _ g => hartGprs g = withBootArgs (hartGprs f) (f .mhartid) 0x1000)
      (init_boot_requirements ()) f := by
  boot_peel
  exact bootFin_pure _ _ _ rfl

private theorem boot_gprs (hid : BitVec 64) (f : BootRegs) :
    BootFin (fun _ g => hartGprs g = withBootArgs (hartGprs f) hid 0x1000) (bootProg hid) f := by
  rw [bootProg_eq]
  obtain ⟨⟨⟩,g,hg,hb⟩ := bootFin_boardInit hid f
  apply bootFin_step _ _ _ _ _ _ hg
  obtain ⟨⟨⟩,t,ht,hp⟩ := bootFin_init_model hid f g hb
  apply bootFin_step _ _ _ _ _ _ ht
  apply (firmware_gprs t).mono
  intro _ u hu
  rw [hu,outcome (model_gprs _ _ _ hb) ht,outcome (board_gprs _ _) hg,hp.2.2.2.2.1]

/-- Values at the end of the Sail boot program, before firmware. -/
theorem bootArguments {cores : Nat} (cpu : Fin cores) :
    hartGprs (bootLand cpu) = withBootArgs (hartGprs bootSeed) (bootHid cpu) 0x1000 :=
  outcome (boot_gprs (bootHid cpu) bootSeed) (bootRun_bootLand cpu)

omit platform in
private theorem landAt_gprs (hid blob : PAddr) (f : RegFile) :
    hartGprs (Reset.landAt hid blob f) = withBootArgs ((hartGprs f).set 4 Bare.entryPC) hid blob :=
  rfl

/-- Avoid evaluating bootLand when inspecting the handoff file.
The firmware sets x5, x10 and x11 itself. -/
theorem bootGprs {cores : Nat} (cpu : Fin cores) (hid blob : PAddr) :
    hartGprs (Reset.landAt hid blob (bootLand cpu)) = hartGprs (Reset.landAt hid blob bootSeed) := by
  rw [landAt_gprs,landAt_gprs,bootArguments]
  rfl

end M0.Runtime
