import M0.CpuLocal.Publish

/-! Reserve the two writable slots and the remaining instruction
windows for the CPU ID stores. The continuation from a GP-aware
cutpoint is separate from the current reset witness. -/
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

def primaryGP (v : Addr) : Bool := v == KA.cpuLocal

def bound := stoppedWith (GF := GF) primaryGP hart

def metaState (ro dt : Bytes) : IProp GF := iprop%
  atMeta hart ∗ ∃ (xs : Bytes), owns (KernelInit.work xs (Logger.levels ro dt))

theorem installIds {c : MConf} (hc : Config (GF := GF) c)
    (ro dt ys zs : Bytes) (fr : IProp GF) :
    path hart c storePC iprop(bound ro dt ∗ block countPA 4 zs ∗ block idPA 4 ys ∗ fr)
      idRows KA.frameMeta iprop(metaState ro dt ∗ fr) := by
  intro img ho
  unfold resumeAt bound stoppedWith State.own metaState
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

/-- A GP-aware predecessor must establish 'bound'. The current theorem
'witness_cpuLocal' ends at the same PC with the weaker 'CpuLocal.stopped'. -/
theorem toMeta {img : Image} {data : Fdt.Header} {σ : MState} {fr : IProp GF}
    (hi : IdInput img data) (hfit : img.fits = true) (hs : Seed (σ.regs hart))
    (ro dt : Bytes)
    (prev : stage img data σ afterCpuLocal CpuLocal.allRows storePC (bound ro dt) fr) :
    stage img data σ afterIds idRows KA.frameMeta (metaState ro dt) fr := by
  have hx := prev.reserve hfit idPA 4 true hi.idWritable (by decide +kernel) slots_free.1
  have hy := hx.reserve hfit countPA 4 true hi.countWritable (by decide +kernel) slots_free.2
  exact hy.withFrame hfit hs hi.extension (fun hk => installIds hk ro dt _ _ _)

/-- The processor search, its aligned copy, the single-processor fast
path and CPU-local access preserve the GP predicate at logger return. -/
theorem toMetaFromLogger {img : Image} {data : Fdt.Header} {σ : MState} {fr : IProp GF}
    (hi : IdInput img data) (hfit : img.fits = true) (hs : Seed (σ.regs hart))
    (prev : stage img data σ afterLogger Logger.allRows Logger.retPC
      (Logger.running primaryGP hart (roBytes img) (fun i => data (40 + i))) fr) :
    stage img data σ afterIds idRows KA.frameMeta
      (metaState (roBytes img) (fun i => data (40 + i))) fr := by
  have hp := prev.next hfit hs hi.toProcessorsInput.extension
    (fun hk => Processors.executeWith hart hk primaryGP _ _ hi.samples)
  exact toMeta hi hfit hs _ _ (hp.next hfit hs hi.toCpuLocalInput.extension
    (fun hk => executeWith hart hk primaryGP _ _))

def parsedOnPrimary (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterNormalized Normalize.allRows Publish.start
    iprop((parsedWith (GF := GF) primaryGP hart ∗ Normalize.retired) ∗
      Normalize.spare (roBytes img) (fun i => data (40 + i)))

def metaPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterIds idRows KA.frameMeta
    (metaState (GF := GF) (roBytes img) (fun i => data (40 + i))) (loggerFrame data (σ.regs hart))

/-- A strengthened return from parse_memory_regions suffices for both
stores. GP is threaded through every intervening call and atomic retry. -/
theorem toMetaFromParser {img : Image} {data : Fdt.Header} {σ : MState}
    (hi : IdInput img data) (hfit : img.fits = true) (hs : Seed (σ.regs hart))
    (prev : parsedOnPrimary (GF := GF) img data σ) :
    metaPrefix (GF := GF) img data σ := by
  unfold parsedOnPrimary at prev
  have pub := prev.withFrame hfit hs hi.toPublishedInput.extension
    (fun hk => publishResult data _ hk _ _ primaryGP)
  have cpu := pub.withFrame hfit hs hi.toIsaInput.extension
    (fun hk => beginInit data _ hk _ _ hi.cpu hi.ext primaryGP)
  have isa := cpu.withFrame hfit hs hi.toExtensionsInput.extension
    (fun hk => finishInit data _ hk _ _ primaryGP)
  have alloc := isa.withFrame hfit hs hi.toAllocatorInput.extension
    (fun hk => startAllocator data _ hk _ _ primaryGP)
  have obj := alloc.reserve hfit Logger.objectPA 16 true hi.writable (by decide +kernel) object_free
  exact toMetaFromLogger hi hfit hs (obj.withFrame hfit hs hi.toLoggerInput.extension
    (fun hk => startLogger data _ hk _ _ _ hi.table primaryGP))

end M0.Reset
