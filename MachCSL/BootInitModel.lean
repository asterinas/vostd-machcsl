/-
Boot-time validation and architectural reset over an arbitrary initial register
file. The generated model updates dependent CSRs after writing MISA. Checking
each update separately keeps the kernel proof terms small. The frame of each
step records exactly which register may have changed.

The board leaves MIE and MIDELEG to the caller. Starting with zero, the reset
retains MIE and sets the mandatory guest interrupt delegation bits in MIDELEG.
-/
import MachCSL.URunRW
import MachCSL.BootBoard
import MachCSL.BootPmp

namespace MachCSL
set_option Elab.async false

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

/-- Rocq `post_ok` = `reset_regs`: the reset facts of a booted hart with id
`hid` and PMA table `pma`. -/
def bootPost (hid : BitVec 64) (pma : List PMA_Region) (initial f : BootRegs) : Prop :=
  f .PC = 0x80000000#64 ∧
  f .nextPC = 0x80000000#64 ∧
  f .cur_privilege = Privilege.Machine ∧
  f .hart_state = HartState.HART_ACTIVE () ∧
  f .mhartid = hid ∧
  f .mstatus = 0xA00000000#64 ∧
  f .misa = resetMisa ∧
  f .mseccfg = 0#64 ∧
  f .menvcfg = 0#64 ∧
  f .htif_tohost_base = none ∧
  f .elp = landing_pad_bits_backwards landing_pad_expectation.NO_LP_EXPECTED ∧
  f .pma_regions = pma ∧
  (initial .mie = 0#64 → f .mie = 0#64) ∧
  (initial .mideleg = 0#64 → f .mideleg = 0x1444#64) ∧
  -- the spec's own `reset_pmp`, derived per entry over the open file
  pmpAllOff (f .pmpcfg_n) ∧
  f .senvcfg = 0#64 ∧
  -- mstateen0 from the spec's `reset_stateen`; sstateen0 from the board
  f .mstateen0 = 0#64 ∧
  f .sstateen0 = 0#32

/- Evaluate each closed configuration check separately. In particular the
PMA validation consumes the board table after the register reads. -/
private theorem boot_check_privs : check_privs () = true := by kernel_rfl
private theorem boot_check_tvecs : check_tvecs () = true := by kernel_rfl
private theorem boot_check_mutable_misa : check_mutable_misa () = true := by kernel_rfl
private theorem boot_check_mstatus_fields : check_mstatus_fields () = true := by kernel_rfl
private theorem boot_check_physaddr_bits : check_physaddr_bits () = true := by kernel_rfl
private theorem boot_check_mmu_config : check_mmu_config () = pure true := by kernel_rfl
private theorem boot_check_vlen_elen : check_vlen_elen () = true := by kernel_rfl
private theorem boot_check_vext_config : check_vext_config () = true := by kernel_rfl
private theorem boot_check_pmp : check_pmp () = true := by kernel_rfl
private theorem boot_check_misc_extension_dependencies : check_misc_extension_dependencies () = pure true := by kernel_rfl
private theorem boot_check_extension_param_constraints : check_extension_param_constraints () = true := by kernel_rfl
private theorem boot_check_version_constraints : check_version_constraints () = true := by kernel_rfl
private theorem boot_check_platform_constraints : check_platform_constraints () = true := by kernel_rfl
private theorem boot_check_stateen_config : check_stateen_config () = true := by kernel_rfl

private theorem boot_check_mmio : check_mmio_devices () = pure true := by kernel_rfl

private theorem boot_check_pma : check_pma_regions bootPMA (zeros (n := 64)) (zeros (n := 64))
    { zama16b := true, ziccamoa := true, ziccamoc := true, ziccif := true, zicclsm := true,
      ziccrse := true, ssccptr := true, svadu := true } false = true := by kernel_rfl

private theorem bootFin_mem_layout (f : BootRegs) (hpma : f .pma_regions = bootPMA) :
    BootFin (fun ok g => ok = true ∧ g = f) (check_mem_layout ()) f := by
  boot_peel
  simp only [boot_check_pma]
  refine bootFin_pure _ _ _ ?_
  exact ⟨rfl, rfl⟩

private theorem bootFin_validate (f : BootRegs) (hpma : f .pma_regions = bootPMA) :
    BootFin (fun ok g => ok = true ∧ g = f) (config_is_valid ()) f := by
  unfold config_is_valid
  simp only [sail_andM, pure_bind, ↓reduceIte, boot_check_mmio, boot_check_privs,
    boot_check_tvecs,
    boot_check_mutable_misa,
    boot_check_mstatus_fields,
    boot_check_physaddr_bits,
    boot_check_mmu_config,
    boot_check_vlen_elen,
    boot_check_vext_config,
    boot_check_pmp,
    boot_check_misc_extension_dependencies,
    boot_check_extension_param_constraints,
    boot_check_version_constraints,
    boot_check_platform_constraints,
    boot_check_stateen_config]
  apply bootFin_seq _ _ _ _ _ (bootFin_mem_layout f hpma)
  rintro _ _ ⟨rfl, rfl⟩
  exact bootFin_pure _ _ _ (And.intro rfl rfl)

/- Split the generated MISA reset immediately before CSR legalization.
`reset_misa_steps` verifies the split against the generated function. -/
open LeanRV64D.Register LeanRV64D.extension in
private def bootMisaBits : SailM Unit := do
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 0 0
    (bool_to_bit (hartSupports Ext_A)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 2 2
    (bool_to_bit (hartSupports Ext_C)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 1 1
    (bool_to_bit (hartSupports Ext_B)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 7 7
    (bool_to_bit (hartSupports Ext_H)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 12 12
    (bool_to_bit (hartSupports Ext_M)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 20 20
    (bool_to_bit (hartSupports Ext_U)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 18 18
    (bool_to_bit (hartSupports Ext_S)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 21 21
    (bool_to_bit (hartSupports Ext_V)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 4 4 (bool_to_bit Functions.base_E_enabled))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 8 8
    (Complement.complement (_get_Misa_E (← readReg misa))))
  let _ ← (( do
    if (((hartSupports Ext_F) && (hartSupports Ext_Zfinx)) : Bool)
    then (internal_error "sys/sys_control.sail" 524 "F and Zfinx cannot both be enabled!")
    else (pure ()) ) : SailM Unit )
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 5 5
    (bool_to_bit (hartSupports Ext_F)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 3 3
    (bool_to_bit (hartSupports Ext_D)))
  writeReg misa (Sail.BitVec.updateSubrange (← readReg misa) 23 23
    (bool_to_bit plat_has_non_standard_extensions))
  (pure (csr_write_callback (← (csr_name_map_backwards "misa")) (← readReg misa)))

private theorem reset_misa_steps :
    reset_misa () = bootMisaBits >>= fun _ => update_csrs_for_misa () := by
  unfold reset_misa bootMisaBits
  simp only [bind_assoc, pure_bind]

private theorem bootFin_misaBits (f : BootRegs) (hm : f .misa = 0x8000000000000000#64) :
    BootFin (fun _ g => BootFrameExcept .misa g f ∧ g .misa = resetMisa) bootMisaBits f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨?_, ?_⟩
  · intro r hr
    simp only [BootRegs.set_other _ _ _ _ hr]
  · boot_lk
    kernel_rfl

private theorem bootFin_set (f : BootRegs) (r : Register) (v : RegisterType r) :
    bootRun (writeReg r v) f = some ((), f.set r v) := by rfl

private theorem bootFin_reset_triggers (f : BootRegs) :
    BootFin (fun _ g => BootFrameExcept .tinfos g f) (reset_triggers ()) f := by
  boot_peel
  refine bootFin_pure _ _ _ ?_
  intro r hr
  simp only [BootRegs.set_other _ _ _ _ hr]

private theorem bootFin_mstatus (f : BootRegs) (hm : f .misa = resetMisa)
    (h : f .mstatus = 0xA00000000#64) :
    BootFin (fun _ g => BootFrameExcept .mstatus g f ∧ g .mstatus = 0xA00000000#64)
      (update_mstatus_for_misa ()) f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  boot_lk
  kernel_rfl

private theorem bootFin_menvcfg (f : BootRegs) (hm : f .misa = resetMisa)
    (h : f .menvcfg = 0#64) :
    BootFin (fun _ g => BootFrameExcept .menvcfg g f ∧ g .menvcfg = 0#64)
      (update_menvcfg_for_misa ()) f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  boot_lk
  kernel_rfl

private theorem bootFin_mseccfg (f : BootRegs) (hm : f .misa = resetMisa)
    (h : f .mseccfg = 0#64) :
    BootFin (fun _ g => BootFrameExcept .mseccfg g f ∧ g .mseccfg = 0#64)
      (update_mseccfg_for_misa ()) f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  boot_lk
  kernel_rfl

private theorem bootFin_mideleg (f : BootRegs) (hm : f .misa = resetMisa) :
    BootFin (fun _ g => BootFrameExcept .mideleg g f ∧ (f .mideleg = 0#64 → g .mideleg = 0x1444#64))
      (update_mideleg_for_misa ()) f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  intro h
  rw [BootRegs.set_same, h]
  kernel_rfl

private theorem bootFin_medeleg (f : BootRegs) (hm : f .misa = resetMisa) :
    BootFin (fun _ g => BootFrameExcept .medeleg g f)
      (update_medeleg_for_misa ()) f := by
  boot_peel
  exact bootFin_pure _ _ _ (fun _ hr => BootRegs.set_other _ _ _ _ hr)

private theorem bootFin_mie (f : BootRegs) (hm : f .misa = resetMisa) :
    BootFin (fun _ g => BootFrameExcept .mie g f ∧ (f .mie = 0#64 → g .mie = 0#64))
      (update_mie_for_misa ()) f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  intro h
  rw [BootRegs.set_same, h]
  kernel_rfl

private theorem bootFin_mip (f : BootRegs) (hm : f .misa = resetMisa)
    (he : f .menvcfg = 0#64) (hh : f .henvcfg = 0#64) :
    BootFin (fun _ g => BootFrameExcept .mip g f)
      (update_mip_for_misa ()) f := by
  boot_peel
  exact bootFin_pure _ _ _ (fun _ hr => BootRegs.set_other _ _ _ _ hr)

open LeanRV64D.Register in
private def boot_mstateen0 : SailM Unit := do
  writeReg mstateen0 (← (legalize_mstateen0 (Mk_Mstateen0 (zeros (n := 64))) (zeros (n := 64))))

private theorem bootFin_mstateen0 (f : BootRegs) (hm : f .misa = resetMisa) :
    BootFin (fun _ g => BootFrameExcept .mstateen0 g f ∧ g .mstateen0 = 0#64) boot_mstateen0 f := by
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  boot_lk
  kernel_rfl

private theorem bootRead (f : BootRegs) (r : Register) :
    bootRun (readReg r) f = some (f r, f) := by rfl

private theorem bootFin_legalize_mstateen (f : BootRegs) (hm : f .misa = resetMisa) :
    BootFin (fun x g => x = 0#64 ∧ g = f) (legalize_mstateen0 0#64 0#64) f := by
  -- Keep the trailing continuation explicit during symbolic execution.
  rw [← bind_pure (legalize_mstateen0 0#64 0#64)]
  boot_peel
  refine bootFin_pure _ _ _ ⟨?_, rfl⟩
  kernel_rfl

private theorem bootFin_get_mstateen (f : BootRegs) (hm : f .misa = resetMisa) (hs : f .mstateen0 = 0#64) :
    BootFin (fun x g => x = 0#64 ∧ g = f) (get_mstateen 0) f := by
  have hget : get_mstateen 0 = (do
      legalize_mstateen0 (← readReg Register.mstateen0) (← readReg Register.mstateen0)) := by
    rw [get_mstateen.eq_1]
    simp only [show LeanRV64D.not (is_mstateen_accessible ()) = false by decide +kernel,
      Bool.false_eq_true, ite_false]
    rw [read_mstateen0.eq_1]
  rw [hget]
  apply bootFin_step _ _ _ _ _ _ (bootRead _ .mstateen0)
  apply bootFin_step _ _ _ _ _ _ (bootRead _ .mstateen0)
  rw [hs]
  exact bootFin_legalize_mstateen f hm

open LeanRV64D.Register in
private def boot_hstateen0 : SailM Unit := do
  writeReg hstateen0 (← (legalize_hstateen0 (← readReg hstateen0) (← readReg hstateen0)))

private theorem bootFin_hstateen0 (f : BootRegs) (hm : f .misa = resetMisa) (hs : f .mstateen0 = 0#64) :
    BootFin (fun _ g => BootFrameExcept .hstateen0 g f) boot_hstateen0 f := by
  simp only [boot_hstateen0, legalize_hstateen0, get_hstateen_mask, bind_assoc]
  apply bootFin_step _ _ _ _ _ _ (bootRead _ .hstateen0)
  apply bootFin_step _ _ _ _ _ _ (bootRead _ .hstateen0)
  apply bootFin_seq _ _ _ _ _ (bootFin_get_mstateen f hm hs)
  rintro _ _ ⟨rfl, rfl⟩
  boot_peel
  exact bootFin_pure _ _ _ (fun _ hr => BootRegs.set_other _ _ _ _ hr)

open LeanRV64D.Register in
private def boot_sstateen0 : SailM Unit := do
  writeReg sstateen0 (← (legalize_sstateen0 (← readReg sstateen0) (← readReg sstateen0)))

private theorem bootFin_sstateen0 (f : BootRegs) (hm : f .misa = resetMisa) (hs : f .sstateen0 = 0#32) (hp : f .cur_privilege = Privilege.Machine) (h0 : f .mstateen0 = 0#64) :
    BootFin (fun _ g => BootFrameExcept .sstateen0 g f ∧ g .sstateen0 = 0#32) boot_sstateen0 f := by
  simp only [boot_sstateen0, legalize_sstateen0, get_sstateen_mask, bind_assoc]
  apply bootFin_step _ _ _ _ _ _ (bootRead _ .sstateen0)
  apply bootFin_step _ _ _ _ _ _ (bootRead _ .sstateen0)
  apply bootFin_seq _ _ _ _ _ (bootFin_get_mstateen f hm h0)
  rintro _ _ ⟨rfl, rfl⟩
  boot_peel
  refine bootFin_pure _ _ _ ⟨fun _ hr => BootRegs.set_other _ _ _ _ hr, ?_⟩
  rw [BootRegs.set_same, hs]
  kernel_rfl

open LeanRV64D.Register in
private theorem reset_stateen_steps : reset_stateen () = (do
  boot_mstateen0
  boot_hstateen0
  boot_sstateen0
  writeReg mstateen1 (legalize_mstateen1 (Mk_Mstateen1 (zeros (n := 64))) (zeros (n := 64)))
  writeReg mstateen2 (legalize_mstateen2 (Mk_Mstateen2 (zeros (n := 64))) (zeros (n := 64)))
  writeReg mstateen3 (legalize_mstateen3 (Mk_Mstateen3 (zeros (n := 64))) (zeros (n := 64)))) := by
  unfold reset_stateen boot_mstateen0 boot_hstateen0 boot_sstateen0
  simp only [bind_assoc]

/- Pause the generic reset walker before the state-enable checks. Their
lemmas use facts about MISA, privilege and other state-enable registers. -/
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

/-- Rocq `exec_init_model`: from a file the board has initialised, the model's
own `init_model ""` lands in a file satisfying `bootPost`. -/
theorem bootFin_init_model (hid : BitVec 64) (initial f : BootRegs) (hb : bootBoardOk hid initial f) :
    BootFin (fun _ f' => bootPost hid bootPMA initial f') (init_model "") f := by
  obtain ⟨hmisa, hmstat, hmsec, hmenv, hhtif, hpma, hpcr, hmhid, hmie, hmdl, hsenv, hsse, hhenv⟩ := hb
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
  rintro _ _ hframemedeleg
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
  refine bootFin_pure _ _ _
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals boot_lk
  all_goals first | rfl | assumption | decide +kernel | skip
  · intro h
    apply h_mie
    boot_lk
    rfl
  · intro h
    have h0 := h_mideleg (by boot_lk; rfl)
    rw [h0]
    decide +kernel

end MachCSL
