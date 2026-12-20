import MachCSL.BootInitModel
import MachCSL.BootReset
import MachCSL.UTrigger
import MachCSL.MConf

/-! Compose the board, ISA reset and firmware proofs. The V2 board
initializer preserves the initial mie and mideleg before ISA reset.
Keep conclusions about zero inputs separate from unconditional pins. -/

namespace MachCSL

open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-- Rocq `exec_init_boot_requirements`: a0/a1 are not reset facts, so the
firmware step keeps `bootPost`. -/
theorem bootFin_init_boot_requirements (hid : BitVec 64) (pma : List PMA_Region) (initial f : BootRegs)
    (hp : bootPost hid pma initial f) :
    BootFin (fun _ f' => bootPost hid pma initial f') (init_boot_requirements ()) f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hp
  boot_peel
  refine bootFin_pure _ _ _
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals boot_lk
  all_goals first | rfl | assumption

theorem bootProg_eq (hid : BitVec 64) :
    bootProg hid = (do boardInit hid; init_model ""; init_boot_requirements ()) := by
  unfold bootProg boardInit
  simp only [bind_assoc]

theorem bootFin_bootProg (hid : BitVec 64) (initial : BootRegs) :
    BootFin (fun _ f' => bootPost hid bootPMA initial f') (bootProg hid) initial := by
  rw [bootProg_eq]
  refine bootFin_seq _ _ _ _ _ (bootFin_boardInit hid initial) ?_
  rintro - f₁ hb
  refine bootFin_seq _ _ _ _ _ (bootFin_init_model hid initial f₁ hb) ?_
  rintro - f₂ hp
  exact bootFin_init_boot_requirements hid bootPMA initial f₂ hp

/-- The run from any initial register file reaches the postcondition. -/
theorem bootPost_of_run (cpu : CPU) (initial f : RegFile)
    (h : bootRun (bootProg (bootHid cpu)) initial = some ((), f)) :
    bootPost (bootHid cpu) bootPMA initial f := by
  obtain ⟨_, f', h', hp⟩ := bootFin_bootProg (bootHid cpu) initial
  rw [h] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨-, rfl⟩ := h'
  exact hp

/-- The interrupt registers after reset when both inputs are zero. -/
theorem bootRun_interrupts_of_zero (cpu : CPU) (initial f : RegFile)
    (h : bootRun (bootProg (bootHid cpu)) initial = some ((), f))
    (hmie : initial .mie = 0#64) (hdeleg : initial .mideleg = 0#64) :
    f .mie = 0#64 ∧ f .mideleg = 0x1444#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩ := bootPost_of_run cpu initial f h
  exact ⟨h1 hmie, h2 hdeleg⟩

theorem bootLand_interrupts (cpu : CPU) :
    bootLand cpu .mie = 0#64 ∧ bootLand cpu .mideleg = 0x1444#64 :=
  bootRun_interrupts_of_zero cpu bootSeed _ (bootRun_bootLand cpu) rfl rfl

/-! ## Reset facts independent of initial register values -/

/-- The register values common to all runs. The PMP configuration is
described separately by `pmpAllOff`. -/
def resetValRun (cpu : CPU) : (r : Register) → Option (RegisterType r)
  | .cur_privilege => some Privilege.Machine
  | .hart_state => some (HartState.HART_ACTIVE ())
  | .misa => some resetMisa
  | .mstatus => some 0xA00000000#64
  | .menvcfg => some 0#64
  | .mseccfg => some 0#64
  | .elp => some 0#1
  | .senvcfg => some 0#64
  | .mstateen0 => some 0#64
  | .sstateen0 => some 0#32
  | .pma_regions => some bootPMA
  | .htif_tohost_base => some none
  | .PC => some 0x80000000#64
  | .nextPC => some 0x80000000#64
  | .mhartid => some (bootHid cpu)
  | _ => none

/-- Rocq `reset_regs`: the derived pins and `pmpAllOff`. -/
def resetRegsRun (cpu : CPU) (f : RegFile) : Prop :=
  (∀ (r : Register) (v : RegisterType r), resetValRun cpu r = some v → f r = v) ∧
    pmpAllOff (f .pmpcfg_n)

theorem resetRegsRun_of_bootPost (cpu : CPU) (initial f : RegFile)
    (h : bootPost (bootHid cpu) bootPMA initial f) :
    resetRegsRun cpu f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨fun r v hv => ?_, h15⟩
  unfold resetValRun at hv
  split at hv <;> (try simp only [Option.some.injEq, reduceCtorEq] at hv) <;> subst hv <;>
    assumption

theorem resetRegsRun_of_run (cpu : CPU) (initial f : RegFile)
    (h : bootRun (bootProg (bootHid cpu)) initial = some ((), f)) : resetRegsRun cpu f :=
  resetRegsRun_of_bootPost cpu initial f (bootPost_of_run cpu initial f h)

/-- Every hart of every allowed power-on state satisfies the common reset facts. -/
theorem bootFacts_resetRegsRun {image : BootImage} {σ : MState} (h : bootFacts image σ) (cpu : CPU) :
    resetRegsRun cpu (σ.regs cpu) := by
  obtain ⟨initial, hr⟩ := h.2.2.2.1 cpu
  exact resetRegsRun_of_run cpu initial _ hr

/-- Project the mutable machine configuration directly from a register file. -/
def MConf.ofRegs (f : RegFile) : MConf where
  mstatus := f .mstatus
  mie := f .mie
  mideleg := f .mideleg
  medeleg := f .medeleg
  mepc := f .mepc
  satp := f .satp
  menvcfg := f .menvcfg
  mcounteren := f .mcounteren
  mtimecmp := f .mtimecmp
  stimecmp := f .stimecmp
  pmpcfg := f .pmpcfg_n
  pmpaddr := f .pmpaddr_n

def BootGarb.ofRegs (f : RegFile) (off : pmpAllOff (f .pmpcfg_n)) : BootGarb where
  mie := f .mie
  mideleg := f .mideleg
  medeleg := f .medeleg
  mepc := f .mepc
  satp := f .satp
  stimecmp := f .stimecmp
  mcounteren := f .mcounteren
  mtimecmp := f .mtimecmp
  pmpcfg := f .pmpcfg_n
  pmpaddr := f .pmpaddr_n
  pmpOff := off

/-- The full configuration, including both interrupt registers, agrees
with the register file for every reset satisfying the common facts. -/
theorem bootConfOf_resetRegsRun {cpu : CPU} {f : RegFile} (h : resetRegsRun cpu f) :
    bootConfOf (BootGarb.ofRegs f h.2) = MConf.ofRegs f := by
  unfold MConf.ofRegs
  rw [h.1 .mstatus 0xA00000000#64 rfl, h.1 .menvcfg 0#64 rfl]
  rfl

theorem bootFacts_bootConfOf {image : BootImage} {σ : MState} (h : bootFacts image σ) (cpu : CPU) :
    ∃ z : BootGarb, bootConfOf z = MConf.ofRegs (σ.regs cpu) :=
  ⟨_, bootConfOf_resetRegsRun (bootFacts_resetRegsRun h cpu)⟩

theorem bootLand_resetRegsRun (cpu : CPU) : resetRegsRun cpu (bootLand cpu) :=
  resetRegsRun_of_run cpu bootSeed _ (bootRun_bootLand cpu)

theorem bootWitness_resetRegsRun (image : BootImage) (g : GState) (cpu : CPU) :
    resetRegsRun cpu ((bootWitness image g).m.regs cpu) :=
  bootLand_resetRegsRun cpu

/-- In addition to the common reset facts, the concrete witness has no
pending trigger write and the `hstatus` required by `hwVal`. -/
private theorem bootLand_extra :
    ∀ cpu : CPU, let f := bootLand cpu
      f .hstatus = 0x200000000#64 ∧
      (f .written_trigger_index).isNone = true := by
  unfold CPU NCPU
  decide +kernel

/-- Check every hardware pin, including registers outside `resetValRun`.
A client of an arbitrary power-on state must establish those separately. -/
theorem bootLand_hwVal (cpu : CPU) (r : Register) (v : RegisterType r)
    (hv : hwVal r = some v) : bootLand cpu r = v := by
  have pins := (bootLand_resetRegsRun cpu).1
  obtain ⟨hs, hw⟩ := bootLand_extra cpu
  have hn := Option.isNone_iff_eq_none.mp hw
  unfold hwVal at hv
  split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv
  all_goals first | exact pins _ _ rfl | assumption | exact bootLand_triggers cpu

end MachCSL
