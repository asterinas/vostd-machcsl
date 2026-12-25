import M0.Allocator.Boot

/-! From reset to the successful return of the early allocator.
The original published list and all lock state are retained. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


def Allocator.allRows := Extensions.allRows ++ Allocator.extraRows
def allocatorPCs := extensionsPCs ++ Allocator.extraRows.map Prod.fst

theorem allocator_count : allocatorPCs.length = 3768 ∧ allocatorPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

theorem allocator_free : ∀ a ∈ unread Allocator.extraRows [], afterExtensions.free a.toNat :=
  afterExtensions.freshBytes [(phys KA.ostdInit + 0x12, 8), (phys KA.allocatorInit, 0x230)]
    _ _ (by decide +kernel) (by decide +kernel)

structure AllocatorInput (img : Image) (data : Fdt.Header) : Prop extends ExtensionsInput img data where
  allocCode : codeOK img Allocator.extraRows = true
  allocLayout : img.codeLayout Allocator.extraRows = true

theorem AllocatorInput.extension {img : Image} {data : Fdt.Header} (h : AllocatorInput img data) :
    Extension img afterExtensions Extensions.allRows Allocator.extraRows :=
  ⟨h.toExtensionsInput.extension.checked, h.allocCode, h.allocLayout,
    ⟨[], (by intro a ha; contradiction), allocator_free⟩⟩

def afterAllocator := afterExtensions.takeRows Allocator.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def allocatorFrame (data : Fdt.Header) (f : RegFile) (ro dt : Bytes) : IProp GF := iprop%
  Allocator.kept ro dt ∗ lowerStack ∗ initRest data f

theorem startAllocator (data : Fdt.Header) (f : RegFile) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (P : Addr → Bool) :
    path (GF := GF) hart c KernelInit.Cpus.savedPC
      iprop(KernelInit.Isa.initialized P hart ∗ extensionsFrame data f ro dt)
      Allocator.allRows Allocator.retPC
      iprop(Allocator.active P hart ∗ allocatorFrame data f ro dt) := by
  let fr := iprop(lowerStack (GF := GF) ∗ initRest data f)
  have h : KernelInit.Cpus.savedPC = Allocator.callPC := by decide +kernel
  rw [h]
  refine path_subset (((Allocator.boot hart hc ro dt P).frame fr).consequence ?_ ?_)
    (fun _ hx => List.mem_append.mpr (Or.inr hx))
  · unfold extensionsFrame fr
    iintro ⟨H,Ho,Hl,Hb,Hr⟩
    iframe H Ho Hb Hl Hr
  · unfold allocatorFrame fr
    iintro ⟨⟨H,Hb⟩,Hl,Hr⟩
    iframe H Hb Hl Hr

def allocatorPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterAllocator Allocator.allRows Allocator.retPC
    (Allocator.active (GF := GF) (fun _ => true) hart)
    (allocatorFrame data (σ.regs hart) (roBytes img) (fun i => data (40 + i)))

theorem witness_allocator (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : AllocatorInput img data) (g : GState) :
    allocatorPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_extensions (GF := GF) img hc hl hcode hlayout data ha h.toExtensionsInput g
  unfold extensionsPrefix at hp
  refine hp.withFrame hl.fits witness h.extension ?_
  intro c hk
  exact startAllocator data _ hk _ _ (fun _ => true)

end Reset
end M0
