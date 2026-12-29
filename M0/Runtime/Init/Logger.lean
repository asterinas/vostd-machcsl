import M0.Runtime.Init.Logger.Boot
import M0.Memory.Reserve

/-! Check logging setup from the reset witness. The log level table and
the logger's data slot are validated against their original segments. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


def Logger.allRows := Allocator.allRows ++ Logger.extraRows
def loggerPCs := allocatorPCs ++ Logger.extraRows.map Prod.fst

theorem logger_count : loggerPCs.length = 3857 ∧ loggerPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

def withObject := afterAllocator.takeRange Logger.objectPA 16

theorem object_free : afterAllocator.allows Logger.objectPA 16 = true := by decide +kernel

theorem logger_free : ∀ a ∈ unread Logger.extraRows [], withObject.free a.toNat :=
  withObject.freshBytes [(phys KA.ostdInit + 0x18, 0x52), (phys KA.ostdInit + 0x19a, 0x14),
    (phys KA.cmdSlow, 0x8e), (phys KA.commandLine, 10),
    (phys KA.setLogger,0x38)] _ _ (by decide +kernel) (by decide +kernel)

structure LoggerInput (img : Image) (data : Fdt.Header) : Prop extends AllocatorInput img data where
  writable : img.dataLayout Logger.objectPA 16 true = true
  table : Logger.table.matchesBytes (roBytes img) = true
  logCode : codeOK img Logger.extraRows = true
  logLayout : img.codeLayout Logger.extraRows = true

theorem LoggerInput.extension {img : Image} {data : Fdt.Header} (h : LoggerInput img data) :
    Extension img withObject Allocator.allRows Logger.extraRows :=
  ⟨h.toAllocatorInput.extension.checked, h.logCode, h.logLayout,
    ⟨[], (by intro a ha; contradiction), logger_free⟩⟩

def afterLogger := withObject.takeRows Logger.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def loggerFrame (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  Logger.kept ∗ lowerStack ∗ initRest data f

theorem startLogger (data : Fdt.Header) (f : RegFile) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt xs : Bytes) (hr : Logger.table.matchesBytes ro = true) (P : Addr → Bool) :
    path (GF := GF) hart c Allocator.retPC
      iprop(Allocator.active P hart ∗ block Logger.objectPA 16 xs ∗ allocatorFrame data f ro dt)
      Logger.allRows Logger.retPC
      iprop(Logger.running P hart ro dt ∗ loggerFrame data f) := by
  let fr := iprop(lowerStack (GF := GF) ∗ initRest data f)
  rw [show Allocator.retPC = Logger.start from rfl]
  refine path_subset (((Logger.boot hart hc ro dt xs hr P).frame fr).consequence ?_ ?_)
    (fun _ hx => List.mem_append.mpr (Or.inr hx))
  · unfold allocatorFrame fr
    iintro ⟨H,Ho,Hb,Hl,Hr⟩
    iframe H Ho Hb Hl Hr
  · unfold loggerFrame fr
    iintro ⟨⟨H,Hb⟩,Hl,Hr⟩
    iframe H Hb Hl Hr

def loggerPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterLogger Logger.allRows Logger.retPC
    (Logger.running (GF := GF) primaryGP hart (roBytes img) (fun i => data (40 + i)))
    (loggerFrame data (σ.regs hart))

theorem witness_logger (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : LoggerInput img data) (g : GState) :
    loggerPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_allocator (GF := GF) img hc hl hcode hlayout data ha h.toAllocatorInput g
  unfold allocatorPrefix at hp
  have hr := hp.reserve hl.fits Logger.objectPA 16 true h.writable (by decide +kernel) object_free
  refine hr.withFrame hl.fits witness h.extension ?_
  intro c hk
  exact startLogger data _ hk _ _ _ h.table primaryGP

end Reset
end M0
