import M0.Runtime.Init.CpuLocal.Publish

/-! Reserve the two writable slots and the remaining instruction
windows for the CPU ID stores. The bootstrap register is preserved from reset. -/
namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


open CpuLocal

def afterId := afterCpuLocal.takeRange idPA 4
def withIds := afterId.takeRange countPA 4
def afterIds := withIds.takeRows publishRows
def idRows := CpuLocal.allRows ++ publishRows

def idPairs : List (PAddr × PAddr) := [(phys storePC - 2, phys storePC)]

theorem slots_free : afterCpuLocal.allows idPA 4 = true ∧ afterId.allows countPA 4 = true := by
  decide +kernel

theorem id_shared : SharedCode CpuLocal.allRows (overlapBytes idPairs) :=
  overlap_known _ _ (by decide +kernel)

theorem id_free : ∀ a ∈ unread publishRows (overlapBytes idPairs), withIds.free a.toNat :=
  withIds.freshBytes [(phys storePC + 2, 6), (phys KA.ostdInit + 0xe0,0x16)]
    _ _ (by decide +kernel) (by decide +kernel)

structure IdInput (img : Image) (data : Fdt.Header) : Prop extends CpuLocalInput img data where
  idWritable : img.dataLayout idPA 4 true = true
  countWritable : img.dataLayout countPA 4 true = true
  idCode : codeOK img publishRows = true
  idLayout : img.codeLayout publishRows = true

theorem IdInput.extension {img : Image} {data : Fdt.Header} (h : IdInput img data) :
    Extension img withIds CpuLocal.allRows publishRows :=
  ⟨h.toCpuLocalInput.extension.checked, h.idCode, h.idLayout,
    ⟨_, id_shared, id_free⟩⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def bound := CpuLocal.stopped (GF := GF) hart

def metaState (ro dt : Bytes) : IProp GF := iprop%
  atMeta hart ∗ ∃ (xs : Bytes), owns (KernelInit.work xs (Logger.levels ro dt))

theorem installIds {c : MConf} (hc : Config (GF := GF) c)
    (ro dt ys zs : Bytes) (fr : IProp GF) :
    path hart c storePC iprop(bound ro dt ∗ block countPA 4 zs ∗ block idPA 4 ys ∗ fr)
      idRows KA.frameMeta iprop(metaState ro dt ∗ fr) := by
  intro img ho
  unfold resumeAt bound CpuLocal.stopped stoppedWith State.own metaState
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨%r,%xs,%hr,Hr,Hm⟩,Hz,Hy,Hfr⟩,HΦ⟩
  have h := path_subset (ys := idRows) (CpuLocal.publish hart hc r ys zs hr.1 (beq_iff_eq.mp hr.2))
    (fun _ hx => List.mem_append.mpr (Or.inr hx)) img ho
  simp only [resumeAt,State.own,twoWords,owns,Span.own] at h
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hy Hz
  iintro Hc Hclk Hp Ht H
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe H Hfr
  iexists xs
  iexact Hm

theorem toMeta {img : Image} {data : Fdt.Header} {σ : MState} {fr : IProp GF}
    (hi : IdInput img data) (hfit : img.fits = true) (hs : Seed (σ.regs hart))
    (ro dt : Bytes)
    (prev : stage img data σ afterCpuLocal CpuLocal.allRows storePC (bound ro dt) fr) :
    stage img data σ afterIds idRows KA.frameMeta (metaState ro dt) fr := by
  have hx := prev.reserve hfit idPA 4 true hi.idWritable (by decide +kernel) slots_free.1
  have hy := hx.reserve hfit countPA 4 true hi.countWritable (by decide +kernel) slots_free.2
  exact hy.withFrame hfit hs hi.extension (fun hk => installIds hk ro dt _ _ _)

def metaPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterIds idRows KA.frameMeta
    (metaState (GF := GF) (roBytes img) (fun i => data (40 + i))) (loggerFrame data (σ.regs hart))

theorem witness_meta (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (hi : IdInput img data) (g : GState) :
    metaPrefix (GF := GF) img data (bootWitness (boot img data) g).m :=
  toMeta hi hl.fits witness _ _
    (witness_cpuLocal img hc hl hcode hlayout data ha hi.toCpuLocalInput g)

end M0.Reset
