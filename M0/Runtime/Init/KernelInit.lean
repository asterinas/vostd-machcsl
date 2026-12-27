import M0.Runtime.Init.KernelInit.Once

/-! The third Once has returned. The next instruction calls the early
allocator. Preserve the EarlyBootInfo proof for that consumer. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

namespace Extensions
def extraRows := KernelInit.Isa.onceRows
def allRows := KernelInit.allRows ++ extraRows
end Extensions

def extensionsPCs := isaPCs ++ Extensions.extraRows.map Prod.fst

theorem extensions_count : extensionsPCs.length = 3656 ∧ extensionsPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

def extensionPairs : List (PAddr × PAddr) :=
  [(phys KA.isaSlow + 0xc, phys KA.isaSlow + 0xe)]

theorem extensions_shared : SharedCode KernelInit.allRows (overlapBytes extensionPairs) :=
  overlap_known _ _ (by decide +kernel)

theorem extensions_free : ∀ a ∈ unread Extensions.extraRows (overlapBytes extensionPairs),
    afterIsa.free a.toNat :=
  afterIsa.freshBytes [(phys KA.isaSlow + 0x10, 0x26), (phys KA.isaSlow + 0x6e, 0x16),
    (phys KA.extensionInit + 0x766, 0x3c), (phys KA.extensionInit + 0x7c4, 4)]
    _ _ (by decide +kernel) (by decide +kernel)

structure ExtensionsInput (img : Image) (data : Fdt.Header) : Prop extends IsaInput img data where
  storeCode : codeOK img Extensions.extraRows = true
  storeLayout : img.codeLayout Extensions.extraRows = true

theorem ExtensionsInput.extension {img : Image} {data : Fdt.Header} (h : ExtensionsInput img data) :
    Extension img afterIsa KernelInit.allRows Extensions.extraRows :=
  ⟨h.toIsaInput.extension.checked, h.storeCode, h.storeLayout,
    ⟨_, extensions_shared, extensions_free⟩⟩

def afterExtensions := afterIsa.takeRows Extensions.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def extensionsFrame (data : Fdt.Header) (f : RegFile) (ro dt : Bytes) : IProp GF := iprop%
  earlyObject ∗ lowerStack ∗ KernelInit.Isa.preserved ro dt ∗ initRest data f

theorem finishInit (data : Fdt.Header) (f : RegFile) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (P : Addr → Bool) :
    path (GF := GF) hart c KernelInit.Isa.acquirePC
      iprop(KernelInit.done P hart ro dt ∗ isaFrame data f)
      Extensions.allRows KernelInit.Cpus.savedPC
      iprop(KernelInit.Isa.initialized P hart ∗ extensionsFrame data f ro dt) := by
  let fr := iprop(earlyObject (GF := GF) ∗ lowerStack ∗ initRest data f)
  refine path_subset (((KernelInit.Isa.fromParser hart hc ro dt P).frame fr).consequence ?_ ?_)
    (fun _ hx => List.mem_append.mpr (Or.inr hx))
  · unfold isaFrame fr
    iintro ⟨H,Ho,Hl,Hb,Hr⟩
    iframe H Hb Ho Hl Hr
  · unfold extensionsFrame fr
    iintro ⟨⟨H,Hb⟩,Ho,Hl,Hr⟩
    iframe H Ho Hl Hb Hr

def extensionsPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterExtensions Extensions.allRows KernelInit.Cpus.savedPC
    (KernelInit.Isa.initialized (GF := GF) primaryGP hart)
    (extensionsFrame data (σ.regs hart) (roBytes img) (fun i => data (40 + i)))

theorem witness_extensions (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : ExtensionsInput img data) (g : GState) :
    extensionsPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_isa (GF := GF) img hc hl hcode hlayout data ha h.toIsaInput g
  unfold isaPrefix at hp
  refine hp.withFrame hl.fits witness h.extension ?_
  intro c hk
  exact finishInit data _ hk _ _ primaryGP

end Reset
end M0
