import M0.Runtime.Init.KernelInit.Isa
import M0.Runtime.Init.Publication

/-! Separate unique fetch sites from repeated visits. Each additional
site must occur on its schedule. Both traces reuse earlier FDT blocks. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

namespace KernelInit

def extraRows := rows linked ++ (Cpus.extraRows ++ Isa.extraRows)
def allRows := Publish.allRows ++ extraRows

theorem counts : (rows linked).length = 26 ∧ Isa.extraRows.length = 753 ∧
    extraRows.length = 897 := by decide +kernel

theorem used (old more : Blocks) (idx : List Nat)
    (h : ((List.range more.length).map (old.length + ·)).isSublist idx = true) :
    ∀ x ∈ code more.flatten, x ∈ code (replay (old ++ more) idx) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  obtain ⟨xs, hx, hm⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' := (List.isSublist_iff_sublist.mp h).subset
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine List.mem_flatMap.mpr ⟨_, hj', ?_⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
  exact hm

theorem cpus_visited : ∀ x ∈ Cpus.extraRows, x ∈ code Cpus.program :=
  used Collect.table Cpus.Sites.all _ (by decide +kernel)

theorem isa_visited : ∀ x ∈ Isa.extraRows, x ∈ code Isa.program :=
  used Cpus.table Isa.Sites.all _ (by decide +kernel)

theorem covered : ∀ x ∈ code Isa.table.flatten, x ∈ allRows := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  simp only [Isa.table,Cpus.table,Collect.table,List.flatten_append,List.mem_append] at hi
  simp only [allRows,extraRows,Publish.allRows,Normalize.allRows,Collect.allRows,List.mem_append]
  rcases hi with ((h | h) | h) | h
  · obtain ⟨xs,hs,hm⟩ := List.mem_flatten.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    left; left; left; left
    apply Reserved.covered [j]
    refine List.mem_map.mpr ⟨i, ?_, rfl⟩
    rw [replay,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getElem?_eq_getElem hj]
    exact hm
  · exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨i,h,rfl⟩))))
  · exact .inr (.inr (.inl (List.mem_map.mpr ⟨i,h,rfl⟩)))
  · exact .inr (.inr (.inr (List.mem_map.mpr ⟨i,h,rfl⟩)))

theorem cpuCoverage : ∀ x ∈ code Cpus.table.flatten, x ∈ allRows := by
  intro x hx
  apply covered
  rw [Isa.table, List.flatten_append, code, List.map_append]
  exact List.mem_append.mpr (Or.inl hx)

theorem callCoverage : ∀ x ∈ rows linked, x ∈ allRows :=
  fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))

end KernelInit

def isaPCs := publishedPCs ++ KernelInit.extraRows.map Prod.fst

theorem isa_count : isaPCs.length = 3621 ∧ isaPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

def isaPairs : List (PAddr × PAddr) :=
  [(phys KA.peekU32 - 2, phys KA.peekU32),
   (phys KA.memchrAligned + 0xbe, phys KA.memchrAligned + 0xc0)]

theorem isa_shared : SharedCode Publish.allRows (overlapBytes isaPairs) :=
  overlap_known _ _ (by decide +kernel)

def isaRanges : Slots := [
  (phys KA.riscv_boot + 0x182, 8), (phys KA.startKernel, 0xc), (phys KA.ostdInit, 0x10),
  (phys KA.extensionInit, 0x7c8), (phys KA.cpus, 0x128), (phys KA.isaSlow, 0x10),
  (phys KA.usableHarts, 0xe8), (phys KA.isaNext, 0x11c), (phys KA.nodeString, 0x3c),
  (phys KA.cstrNew, 0x1a), (phys KA.cstrAsStr, 0x24), (phys KA.cpuProperty, 0xfe),
  (phys KA.peekU32 + 2, 0x30), (phys KA.memchrAligned + 0xc2, 8)]

theorem isa_free : ∀ a ∈ unread KernelInit.extraRows (overlapBytes isaPairs),
    afterPublished.free a.toNat :=
  afterPublished.freshBytes isaRanges _ _ (by decide +kernel) (by decide +kernel)

structure IsaInput (img : Image) (data : Fdt.Header) : Prop extends PublishedInput img data where
  cpu : KernelInit.Cpus.inputOK (roBytes img) (fun i => data (40 + i)) = true
  ext : KernelInit.Isa.inputOK (roBytes img) (fun i => data (40 + i)) = true
  extCode : codeOK img KernelInit.extraRows = true
  extLayout : img.codeLayout KernelInit.extraRows = true

theorem IsaInput.extension {img : Image} {data : Fdt.Header} (h : IsaInput img data) :
    Extension img afterPublished Publish.allRows KernelInit.extraRows :=
  ⟨h.toPublishedInput.extension.checked, h.extCode, h.extLayout,
    ⟨_, isa_shared, isa_free⟩⟩

def afterIsa := afterPublished.takeRows KernelInit.extraRows

end Reset
end M0
