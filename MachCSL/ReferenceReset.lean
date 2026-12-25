import MachCSL.Reference
import MachCSL.BootReset

/-! The reference board preserves the previous initialization results
for every starting register file, including the full PMA register. -/
namespace MachCSL
open LeanRV64D LeanRV64D.Functions
open Sail.ArchSem (FreeM)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def initialWrites (hid : BitVec 64) : SailM Unit := do
  sail_model_init ()
  set_pc_reset_address 0x80000000#64
  writeReg .mhartid hid

private theorem generated_table (hid : BitVec 64) (f : BootRegs) :
    BootFin (fun _ g => g .pma_regions = generatedPMA) (initialWrites hid) f := by
  unfold initialWrites
  boot_peel
  refine bootFin_pure _ _ _ ?_
  boot_lk
  kernel_rfl

private theorem redundant_write (m tail : SailM Unit) (f : BootRegs)
    (hp : BootFin (fun _ g => g .pma_regions = generatedPMA) m f) :
    bootRun (do m; writeReg .pma_regions bootPMA; tail) f = bootRun (do m; tail) f := by
  obtain ⟨_, g, hg, htable⟩ := hp
  have hs : g.set .pma_regions bootPMA = g := by
    funext r
    by_cases hr : r = .pma_regions
    · subst r
      exact (BootRegs.set_same _ _ _).trans (default_pma.trans htable.symm)
    exact BootRegs.set_other _ _ _ _ hr
  refine (bootRun_bind m (fun _ => do writeReg .pma_regions bootPMA; tail) f g () hg).trans ?_
  refine Eq.trans ?_ (bootRun_bind m (fun _ => tail) f g () hg).symm
  exact congrArg (bootRun tail) hs

/-- Reinstalling the reference PMA leaves the result of the unmodified
Sail initialization and reset sequence unchanged. -/
theorem reference_reset (hid : BitVec 64) (f : BootRegs) :
    bootRun (bootProg hid) f = bootRun (do
      sail_model_init ()
      set_pc_reset_address 0x80000000#64
      writeReg .mhartid hid
      init_model ""
      init_boot_requirements ()) f := by
  let tail : SailM Unit := do init_model ""; init_boot_requirements ()
  have h₁ : bootProg hid = (do initialWrites hid; writeReg .pma_regions bootPMA; tail) := by
    unfold bootProg initialWrites tail
    simp only [bind_assoc]
    rfl
  have h₂ : (do
      sail_model_init ()
      set_pc_reset_address 0x80000000#64
      writeReg .mhartid hid
      init_model ""
      init_boot_requirements ()) = (do initialWrites hid; tail) := by
    unfold initialWrites tail
    simp only [bind_assoc]
  exact (congrArg (fun p => bootRun p f) h₁).trans
    ((redundant_write _ tail f (generated_table hid f)).trans
      (congrArg (fun p => bootRun p f) h₂.symm))

end MachCSL
