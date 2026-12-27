import M0.Memory.Init.InitMemRegs
import M0.Boot.Firmware.SbiHandoff
import M0.Boot.Firmware.ResetCsr

/-! Start from the reset hart, before any firmware instruction. The
selection of an admissible seed is explicit. The following conditions
are stronger than the reset facts common to every initial register file. -/

namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def hart : CPU := ⟨0, by decide⟩
def pc : Addr := 0x80000000
def vector : Addr := 0x80000100

/-- The firmware uses the initial hardware configuration, TLB and trap
settings, but installs its own vector, PMP, SATP, MSTATUS and MENVCFG. -/
structure Seed [platform : Board] (f : RegFile) : Prop where
  hardware : pins f = true
  tlb : ∀ i : Fin 64, ((f .tlb)[i.val]).isNone = true
  intr : f .mie &&& ~~~f .mideleg = 0#64
  delegate : (f .medeleg).getLsbD 9 = false
  tc : f .tcontrol = 0#64

/-- Use the actual successful reset run for the chosen hardware hart.
The zero inputs to mie and medeleg are specific to the witness. -/
theorem witnessAt [platform : Board] (cpu : CPU) : Seed (bootLand cpu) := by
  have hr := bootLand_resetRegsRun cpu
  obtain ⟨ht, hc, hd⟩ := bootLand_firmware cpu
  obtain ⟨hm, hm'⟩ := bootLand_interrupts cpu
  refine ⟨?_, ?_, ?_, hd, hc⟩
  · unfold pins
    rw [hr.1 .hart_state _ rfl, hr.1 .misa _ rfl, hr.1 .mseccfg _ rfl, hr.1 .pma_regions _ rfl,
      hr.1 .htif_tohost_base _ rfl, hr.1 .elp _ rfl, hr.1 .senvcfg _ rfl, hr.1 .mstateen0 _ rfl,
      hr.1 .sstateen0 _ rfl, hr.1 .hstatus _ rfl, hr.1 .triggers _ rfl, hr.1 .written_trigger_index _ rfl]
    simp [disabledTriggers]
    decide +kernel
  · intro j
    simp [ht]
  rw [hm, hm']
  decide

theorem witness : Seed (bootLand hart) := witnessAt hart

/-- The mutable configuration after each successive CSR instruction.
The initial `BootGarb` preserves any reset values outside these writes. -/
def address (z : BootGarb) := { bootConfOf z with pmpaddr := pmpaddrStart z.pmpaddr }
def permit (z : BootGarb) := { address z with pmpcfg := pmpcfgStart z.pmpcfg }
def env (z : BootGarb) := { permit z with menvcfg := menvcfgS }
def bare (z : BootGarb) := { env z with satp := 0 }
def mpp (z : BootGarb) := { bare z with mstatus := 0xa00000800 }
def jump (z : BootGarb) := { mpp z with mepc := entryPC }
def supervisor (z : BootGarb) := { jump z with mstatus := 0xa00000080 }

/-- A representative of the handoff state used by `startCells`. Clock
cells are existential, so this makes no claim about elapsed cycles. -/
def landAt (hid blob : Addr) (f : RegFile) : RegFile :=
  let f := f.set .mtvec vector
  let f := f.set .pmpaddr_n (pmpaddrStart (f .pmpaddr_n))
  let f := f.set .pmpcfg_n (pmpcfgStart (f .pmpcfg_n))
  let f := f.set .menvcfg menvcfgS
  let f := f.set .satp 0#64
  let f := f.set .mstatus 0xa00000080#64
  let f := f.set .mepc entryPC
  let f := f.set .x5 entryPC
  let f := f.set .x10 hid
  let f := f.set .x11 blob
  let f := f.set .PC entryPC
  let f := f.set .nextPC entryPC
  f.set .cur_privilege .Supervisor

abbrev land := landAt 0 dtb

theorem Seed.handoffAt [platform : Board] {f : RegFile} (h : Seed f) (hid blob : Addr) :
    HandoffAt (landAt hid blob f) hid blob := by
  refine ⟨rfl, rfl, rfl, h.hardware, rfl, rfl, rfl, h.tlb, rfl, h.intr, ?_,
    pmpEnt0Ok_start (f .pmpcfg_n) (f .pmpaddr_n)⟩
  change smFacts 0xa00000080 false
  unfold smFacts
  decide +kernel

theorem Seed.handoff {f : RegFile} (h : Seed f) : HandoffReady (land f) :=
  h.handoffAt 0 dtb

theorem Seed.ready {f : RegFile} (h : Seed f) : Sbi.Ready (bootConfS (land f)) := by
  refine ⟨?_, rfl, pmpEnt0Ok_start (f .pmpcfg_n) (f .pmpaddr_n), h.delegate⟩
  change ecallMstatus 0xa00000080 = _
  decide +kernel

def outRegsAt (hid blob : Addr) (r : RegMap) : RegMap := ((r.set 5 entryPC).set 10 hid).set 11 blob

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem outRegs_landAt (hid blob : Addr) (cpu : CPU) (f : RegFile) :
    gprFile cpu (outRegsAt hid blob (handoffRegs f)) ⊢@{IProp GF} gprFile cpu (handoffRegs (landAt hid blob f)) := by
  refine BI.Entails.trans (gprFile_gprCells _ _).1 (BI.Entails.trans ?_ (gprFile_gprCells _ _).2)
  exact BI.entails_refl

theorem start_machine [CurCtx] {cpu : CPU} {f : RegFile} (h : Seed f) (hr : resetRegsRun cpu f) :
    regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ⊢@{IProp GF}
      |==> (hartCells cpu f .Machine ∗
        mTrapCells cpu (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst) ∗
        unusedRegs cpu f) :=
  init_hartCells cpu f .Machine h.hardware (hr.1 .cur_privilege _ rfl)
    ((hr.1 .nextPC resetVector rfl).trans (hr.1 .PC resetVector rfl).symm)

end M0.Reset
