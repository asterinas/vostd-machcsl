import M0.Memory.Regions.Reserved.Frame
import M0.Memory.Regions.Reserved.Memory
import M0.Memory.Regions.Reserved.Part8

/-! Combine nine independently checked pieces of the reserved-memory
search with the same read-only input and the same code windows. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

namespace Regions.Reserved

theorem lookup (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (hi : inputOK ro dt = true) :
    path (GF := GF) cpu c Dram.endPC (Dram.result cpu ro dt) allRows cut9.pc (result cpu ro dt) := by
  have run := (step0.path cpu hc ro dt hi).reuse ((step1.path cpu hc ro dt hi).reuse
    ((step2.path cpu hc ro dt hi).reuse ((step3.path cpu hc ro dt hi).reuse
    ((step4.path cpu hc ro dt hi).reuse ((step5.path cpu hc ro dt hi).reuse
    ((step6.path cpu hc ro dt hi).reuse ((step7.path cpu hc ro dt hi).reuse
      (step8.path cpu hc ro dt hi))))))))
  exact (run.frame arrays).consequence (enter cpu ro dt) (leave cpu ro dt)

end Regions.Reserved

namespace Reset

def reservedPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterReserved Reserved.allRows Reserved.cut9.pc
    iprop(Reserved.result (GF := GF) hart (roBytes img) (fun i => data (40 + i)) ∗ Dram.savedStack)

theorem witness_reserved (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : ReservedInput img data) (g : GState) :
    reservedPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_dram (GF := GF) img hc hl hcode hlayout data ha h.toDramInput g
  unfold dramPrefix at hp
  refine hp.next hl.fits witness h.extension ?_
  intro c hk
  exact (Reserved.lookup hart hk _ _ h.lookup).frame _

end Reset
end M0
