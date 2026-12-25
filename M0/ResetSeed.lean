import M0.InitMemRegs
import M0.SbiHandoff
import M0.ResetCsr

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
structure Seed (f : RegFile) : Prop where
  hardware : pins f = true
  tlb : ∀ i : Fin 64, ((f .tlb)[i.val]).isNone = true
  intr : f .mie &&& ~~~f .mideleg = 0#64
  delegate : (f .medeleg).getLsbD 9 = false
  tc : f .tcontrol = 0#64

theorem witness : Seed (bootLand hart) := by
  constructor <;> decide +kernel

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
def land (f : RegFile) : RegFile :=
  let f := f.set .mtvec vector
  let f := f.set .pmpaddr_n (pmpaddrStart (f .pmpaddr_n))
  let f := f.set .pmpcfg_n (pmpcfgStart (f .pmpcfg_n))
  let f := f.set .menvcfg menvcfgS
  let f := f.set .satp 0#64
  let f := f.set .mstatus 0xa00000080#64
  let f := f.set .mepc entryPC
  let f := f.set .x5 entryPC
  let f := f.set .x10 0#64
  let f := f.set .x11 dtb
  let f := f.set .PC entryPC
  let f := f.set .nextPC entryPC
  f.set .cur_privilege .Supervisor

theorem Seed.handoff {f : RegFile} (h : Seed f) : HandoffReady (land f) := by
  refine ⟨rfl, rfl, rfl, h.hardware, rfl, rfl, rfl, h.tlb, rfl, h.intr, ?_,
    pmpEnt0Ok_start (f .pmpcfg_n) (f .pmpaddr_n)⟩
  change smFacts 0xa00000080 false
  unfold smFacts
  decide +kernel

theorem Seed.ready {f : RegFile} (h : Seed f) : Sbi.Ready (bootConfS (land f)) := by
  refine ⟨?_, rfl, pmpEnt0Ok_start (f .pmpcfg_n) (f .pmpaddr_n), h.delegate⟩
  change ecallMstatus 0xa00000080 = _
  decide +kernel

def outRegs (r : RegMap) : RegMap := ((r.set 5 entryPC).set 10 0).set 11 dtb

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem outRegs_land (cpu : CPU) (f : RegFile) :
    gprFile cpu (outRegs (handoffRegs f)) ⊢@{IProp GF} gprFile cpu (handoffRegs (land f)) := by
  refine BI.Entails.trans (gprFile_gprCells _ _).1 (BI.Entails.trans ?_ (gprFile_gprCells _ _).2)
  exact BI.entails_refl

theorem supervisor_land (f : RegFile) (ho : pmpAllOff (f .pmpcfg_n)) :
    supervisor (BootGarb.ofRegs f ho) = MConf.ofRegs (land f) := rfl

theorem start_machine [CurCtx] {f : RegFile} (h : Seed f) (hr : resetRegsRun hart f) :
    regCellsNoPins (regName (GF := GF) hart) f ∗ ctxTok hart curCtx ⊢@{IProp GF}
      |==> (hartCells hart f .Machine ∗ Sbi.machineCells hart f ∗ unusedRegs hart f) :=
  init_hartCells hart f .Machine h.hardware (hr.1 .cur_privilege _ rfl)
    ((hr.1 .nextPC pc rfl).trans (hr.1 .PC pc rfl).symm)

end M0.Reset
