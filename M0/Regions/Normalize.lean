import M0.Regions.Normalize.Return
import M0.Regions.Collect

/-! Execute the two region passes and both epilogues from reset. The two
aligned copies share the implementation checked earlier in the parser. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

namespace Regions.Normalize

def extraRows := Align.rows ++ (loopRows ++ (invokeRows ++ (Merge.rows ++ Restore.rows)))
def allRows := Collect.allRows ++ extraRows

theorem counts : loopRows.length = 5 ∧ invokeRows.length = 9 ∧ extraRows.length = 316 := by
  decide +kernel

theorem visited (table : Blocks) (indices : List Nat)
    (h : (List.range table.length).isSublist indices = true) :
    ∀ x ∈ code table.flatten, x ∈ code (replay table indices) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  refine List.mem_flatMap.mpr ⟨j, (List.isSublist_iff_sublist.mp h).subset (List.mem_range.mpr hj), ?_⟩
  rw [List.getElem?_eq_getElem hj]
  exact hm

theorem alignVisited : ∀ x ∈ Align.rows, x ∈ code Align.program :=
  visited _ _ (by decide +kernel)

theorem mergeVisited : ∀ x ∈ Merge.rows, x ∈ code Merge.program :=
  visited _ _ (by decide +kernel)

theorem copyCovered : ∀ x ∈ Copy.rows, x ∈ Collect.allRows := by
  intro x hx
  simp only [Collect.allRows, Reserved.allRows, Reset.dramRows, Reset.iteratorRows, Search.availableRows, initRows,
    Regions.bufferRows, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr hx))))))))

theorem covered : ∀ x ∈ runRows, x ∈ allRows := by
  intro x hx
  simp only [runRows, bodyRows, bufferRows, returnRows, List.mem_append] at hx
  simp only [allRows, extraRows, List.mem_append]
  rcases hx with ((h | ((h | (h | h)) | h)) | (h | h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inl (copyCovered x h)
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inl (copyCovered x h)
  · exact .inr (.inr (.inr (.inr (.inr h))))

end Regions.Normalize

def normalizedPCs := collectPCs ++ Normalize.extraRows.map Prod.fst

theorem normalized_count : normalizedPCs.length = 2684 ∧ normalizedPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

theorem normalize_free : ∀ a ∈ unread Normalize.extraRows [], afterCollect.free a.toNat :=
  afterCollect.freshBytes [(phys KA.normalizeRegions, 0x3b6),
    (phys KA.parse_memory_regions + 0x45e, 0x28)] _ _ (by decide +kernel) (by decide +kernel)

structure NormalizedInput (img : Image) (data : Fdt.Header) : Prop extends CollectInput img data where
  passCode : codeOK img Normalize.extraRows = true
  passLayout : img.codeLayout Normalize.extraRows = true

theorem NormalizedInput.extension {img : Image} {data : Fdt.Header} (h : NormalizedInput img data) :
    Extension img afterCollect Collect.allRows Normalize.extraRows :=
  ⟨h.toCollectInput.extension.checked, h.passCode, h.passLayout,
    ⟨[], (by intro a ha; contradiction), normalize_free⟩⟩

def afterNormalized := afterCollect.takeRows Normalize.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def normalizedPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterNormalized Normalize.allRows Publish.start
    iprop((Normalize.returned (GF := GF) hart ∗ Normalize.retired) ∗
      Normalize.spare (roBytes img) (fun i => data (40 + i)))

theorem witness_normalized (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : NormalizedInput img data) (g : GState) :
    normalizedPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_collect (GF := GF) img hc hl hcode hlayout data ha h.toCollectInput g
  unfold collectPrefix at hp
  refine hp.next hl.fits witness h.extension ?_
  intro c hk
  exact path_subset (Normalize.normalize hart hk _ _) Normalize.covered

end Reset
end M0
