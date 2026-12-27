import M0.Boot.Stage
import M0.Memory.Regions.DramPath

/-! Continue from reset through construction of the first RAM record
and the terminating firmware memory reservation. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def dramPCs := iteratorPCs ++ Dram.rows.map Prod.fst

theorem dram_count : dramPCs.length = 2283 ∧ dramPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

def dramIntervals : Slots := [
  (phys KA.parse_memory_regions + 0xb8, 0x168), (phys KA.fdtU64, 0xba),
  (phys KA.reservations, 0x1e), (phys KA.reservationFromBytes, 0x17e)]

theorem dram_free : ∀ a ∈ unread Dram.rows [], afterSearch.free a.toNat :=
  afterSearch.freshBytes dramIntervals _ _ (by decide +kernel) (by decide +kernel)

structure DramInput (img : Image) (data : Rust.Fdt.Header) : Prop extends SearchInput img data where
  oldCode : codeOK img PostFdt.rows = true
  tuples : Dram.inputOK (fun i => data (40 + i)) = true
  dramCode : codeOK img Dram.rows = true
  dramLayout : img.codeLayout Dram.rows = true

theorem DramInput.extension {img : Image} {data : Fdt.Header} (h : DramInput img data) :
    Extension img afterSearch iteratorRows Dram.rows :=
  ⟨by rw [iteratorRows, codeOK_append, searchOK img data h.toSearchInput, h.oldCode], h.dramCode, h.dramLayout,
    ⟨[], (by intro a ha; contradiction), dram_free⟩⟩

def afterDram := afterSearch.takeRows Dram.rows
def dramRows := iteratorRows ++ Dram.rows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def dramPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterDram dramRows Dram.endPC
    iprop(Dram.result (GF := GF) hart (roBytes img) (fun i => data (40 + i)) ∗ Dram.savedStack)

theorem witness_dram (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : DramInput img data) (g : GState) :
    dramPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp : stage img data (bootWitness (boot img data) g).m afterSearch iteratorRows
      Search.iteratorPC (Search.found (GF := GF) hart (roBytes img) (fun i => data (40 + i))) :=
    witness_iterator img hc hl hcode hlayout data ha h.toSearchInput g
  refine hp.next hl.fits witness h.extension ?_
  intro c hk
  exact path_subset (Dram.parse hart hk _ _ h.tuples)
    (fun _ hx => List.mem_append.mpr (Or.inr hx))

end Reset
end M0
