import M0.Runtime.Init.CpuLocal.Preserve
import M0.Memory.FrameMeta.Execute

/-! Reuse the published table, the zeroed custom logger flag and the
serial word. A continuation returning the unlocked serial word recovers
the original outer frame. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def formatPCs := metaPCs ++ FrameMeta.extraRows.map Prod.fst

theorem format_count : FrameMeta.logRows.length = 21 ∧ formatPCs.length = 4432 ∧
    formatPCs.Nodup :=
  ⟨by decide +kernel, by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset
open FrameMeta M0.Rust.PostFdt

def formatRows := idRows ++ FrameMeta.extraRows
def afterFormat := afterIds.takeRows FrameMeta.extraRows

theorem format_free : ∀ a ∈ unread FrameMeta.extraRows [], afterIds.free a.toNat :=
  afterIds.freshBytes [(phys KA.frameMeta,0x146), (phys KA.frameMeta + 0x3f2,0xca),
    (phys KA.writeLog,0xe4)] _ _ (by decide +kernel) (by decide +kernel)

structure FormatInput (img : Image) (data : Fdt.Header) : Prop extends IdInput img data where
  formatCode : codeOK img FrameMeta.extraRows = true
  formatLayout : img.codeLayout FrameMeta.extraRows = true

theorem FormatInput.extension {img : Image} {data : Fdt.Header} (h : FormatInput img data) :
    Extension img afterIds idRows FrameMeta.extraRows :=
  ⟨h.toIdInput.extension.checked, h.formatCode, h.formatLayout,
    ⟨[], (by intro a ha; contradiction), format_free⟩⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def formatFrame (data : Fdt.Header) (f : RegFile) : IProp GF := iprop%
  status CpuLocal.idPA 0 ∗ status CpuLocal.countPA 1 ∗ Logger.kept ∗
  lowerStack ∗ (Rust.port 2 -∗ initRest data f)

theorem startMeta (scan : FrameMeta.ScanOK bootConfig Normalize.expected) (data : Fdt.Header) (f : RegFile) {c : MConf}
    (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) hart c KA.frameMeta iprop(metaState ro dt ∗ loggerFrame data f)
      formatRows KA.fmtWrite iprop(atFmt hart ro dt ∗ formatFrame data f) := by
  intro img ho
  unfold resumeAt metaState CpuLocal.atMeta loggerFrame Logger.kept earlyObject initRest
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨Hcpu,Hstack⟩,Hkeep,Hlower,Hrest⟩,HΦ⟩
  icases Hcpu with ⟨%r,%hr,Hr,Hid,Hcount⟩
  icases Hstack with ⟨%xs,Hs⟩
  icases Hkeep with ⟨⟨%vs,%hv,Hv,Hdone⟩,Hlock,Halloc,Hobj,Hisa,Hflag,Ha,Hz,Hd,He,Hout,Hret⟩
  icases Hrest with ⟨%q,%hq,Hheader,Hfdt,Hcopy,Hhart,Hstk,Hport,Hspare,Hroot,Htrap,Hfallback,Hunused⟩
  have h := path_subset (ys := formatRows)
    (scan.toFormat hart hc r xs vs ro dt hr.1 hr.2.1 hr.2.2.1 hv)
    (fun _ hx => List.mem_append.mpr (Or.inr hx)) img ho
  unfold resumeAt State.own at h
  have hs : owns (GF := GF) (KernelInit.work xs (Logger.levels ro dt)) =
      iprop(block KernelInit.floor 0x30d0 xs ∗ owns (Logger.levels ro dt)) := rfl
  have he : owns (GF := GF) (KernelInit.work xs (FrameMeta.tail vs ro dt)) =
      iprop(block KernelInit.floor 0x30d0 xs ∗ owns (FrameMeta.tail vs ro dt)) := rfl
  rw [he,FrameMeta.ownership] at h
  rw [hs]
  icases Hs with ⟨Hs,Hlevels⟩
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hs Hv Hdone Hz Hport Hlevels
  iintro Hc Hclk Hp Ht ⟨Hfmt,Hborrow⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold formatFrame Logger.kept earlyObject borrowed
  icases Hborrow with ⟨Hv,Hdone,Hz⟩
  iframe Hfmt Hid Hcount Hlock Halloc Hobj Hisa Hflag Ha Hz Hd He Hout Hret Hlower
  isplitl [Hv Hdone]
  · iexists vs
    iframe Hv Hdone
    ipureintro; exact hv
  iintro Hport
  unfold initRest
  iexists q
  iframe Hheader Hfdt Hcopy Hhart Hstk Hport Hspare Hroot Htrap Hfallback Hunused
  ipureintro
  exact hq

def formatPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterFormat formatRows KA.fmtWrite
    (atFmt (GF := GF) hart (roBytes img) (fun i => data (40 + i))) (formatFrame data (σ.regs hart))

theorem witness_format (scan : FrameMeta.ScanOK bootConfig Normalize.expected)
    (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (hi : FormatInput img data) (g : GState) :
    formatPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have h := witness_meta (GF := GF) img hc hl hcode hlayout data ha hi.toIdInput g
  unfold metaPrefix at h
  exact h.withFrame hl.fits witness hi.extension (fun hk => startMeta scan data _ hk _ _)

end Reset
end M0
