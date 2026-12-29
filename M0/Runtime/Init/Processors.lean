import M0.Runtime.Init.Processors.Execute

/-! From reset through the processor count and the single-CPU return
from copy_bsp_for_ap. SP is restored and s0 holds the count one. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


def processorsPCs := loggerPCs ++ Processors.extraRows.map Prod.fst

theorem processors_count : processorsPCs.length = 4190 ∧ processorsPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

theorem processors_free : ∀ a ∈ unread Processors.extraRows [], afterLogger.free a.toNat :=
  afterLogger.freshBytes [(phys KA.ostdInit + 0x6a, 0x1e), (phys KA.processorCount,0x234),
    (phys KA.fdtChild,0x136), (phys KA.nodeUsize,0x56),
    (phys KA.copyBsp,0x1e), (phys KA.copyBsp+0xfa,0x1a)]
    _ _ (by decide +kernel) (by decide +kernel)

structure ProcessorsInput (img : Image) (data : Fdt.Header) : Prop extends LoggerInput img data where
  samples : KernelInit.Processors.inputOK (roBytes img) (fun i => data (40 + i)) = true
  smpCode : codeOK img Processors.extraRows = true
  smpLayout : img.codeLayout Processors.extraRows = true

theorem ProcessorsInput.extension {img : Image} {data : Fdt.Header} (h : ProcessorsInput img data) :
    Extension img afterLogger Logger.allRows Processors.extraRows :=
  ⟨h.toLoggerInput.extension.checked, h.smpCode, h.smpLayout,
    ⟨[], (by intro a ha; contradiction), processors_free⟩⟩

def afterProcessors := afterLogger.takeRows Processors.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def processorsPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterProcessors Processors.allRows Processors.Bsp.retPC
    (Processors.done (GF := GF) hart (roBytes img) (fun i => data (40 + i)))
    (loggerFrame data (σ.regs hart))

theorem witness_processors (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : ProcessorsInput img data) (g : GState) :
    processorsPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_logger (GF := GF) img hc hl hcode hlayout data ha h.toLoggerInput g
  unfold loggerPrefix at hp
  refine hp.next hl.fits witness h.extension ?_
  intro c hk
  exact Processors.executeWith hart hk primaryGP _ _ h.samples

end Reset
end M0
