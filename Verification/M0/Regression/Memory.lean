import Verification.M0.Banks
import Verification.M0.Platforms

/-! One eight-slot template, arbitrary actual board size, timebase,
payloads and enabled subset. The same launch proofs cover the low
and high allocation branches and both sides of the linear-map limit. -/
namespace M0.MemoryChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

private def table : CpuTable dt8 := (CpuTable.read dt8).get (by kernel_rfl)
private theorem valid : table.Valid := by decide +kernel
private theorem fullSize : (Fdt.memoryWidths dt8).size ≠ .one := by decide +kernel
private theorem protectedFields : Payloads.protects dt8 = true := by kernel_rfl
private theorem source : Uniform image dt8 := Platforms.layouts dt8 (.tail _ (.tail _ (.tail _ (.head _))))
private theorem slots : table.rows.length = 8 := by kernel_rfl
private theorem length_ok : dt8.size + 4096 ≤ windowBytes := by decide +kernel

-- This is a sufficient bound shared by all masks, including all eight
-- enabled. Other placements can use the exact check instead.
example : bootBytes 8 = 6885376 := by decide +kernel
example : (firmwareFor ⟨0x80000000,128 * 2^20⟩ 0).program = Reset.reference.program := by kernel_rfl
example : (firmwareFor ⟨0x80000000,2^40⟩ 2047).blob = 0xffe00000 := by kernel_rfl
example : (firmwareFor ⟨0x80000000,2^40⟩ 2047).hid.toNat = 2047 := by kernel_rfl
example : windowStart ⟨0x80000000,2^40⟩ windowBytes = 0x7fffe00000 := by kernel_rfl
example : (firmwareFor ⟨0x80000000,2^40⟩ 2048).hid.toNat ≠ 2048 := by decide +kernel

variable [platform : Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

def tree (clock : BitVec 32) (enabled : Nat → Bool) (xs : List (Payloads.Update dt8)) :=
  table.patched (numbered machine.ram clock enabled) xs

/-- No upper RAM bound beyond the board and boot-window classes. The
selected boot slot may be any enabled slot which exists on the board. -/
theorem all_sizes (clock : BitVec 32) (enabled : Nat → Bool) (xs : List (Payloads.Update dt8))
    (ram : 6885376 ≤ machine.ram.size)
    (present : ∀ i < 8, enabled i = true → i < machine.harts)
    (i : Nat) (slot : i < 8) (active : enabled i = true) :
    SupervisorSafety (GF := GF) image (tree clock enabled xs)
      (windowStart machine.ram windowBytes) windowBytes i ∧
    ResetSafety (GF := GF) image (tree clock enabled xs) windowBytes (firmwareFor machine.ram i) := by
  have bank : machine.ram.Within machine.ram := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have base : machine.ram.base = 0x80000000 := Reset.StubWindow.base
  have before : machine.ram.base < Geometry.imageStart := by rw [base]; decide +kernel
  have room : bootBytes (activeSlots table.rows.length enabled).length ≤ machine.ram.size := by
    have count : (activeSlots table.rows.length enabled).length ≤ 8 := by
      unfold activeSlots
      simpa only [List.length_range,slots] using
        (List.length_filter_le enabled (List.range table.rows.length))
    exact Nat.le_trans (bootBytes_mono count) (Nat.le_trans (by decide +kernel) ram)
  have fw : Geometry.imageStart - machine.ram.base = windowBytes := by rw [base]; decide +kernel
  have existsOnBoard : ∀ j < table.rows.length, enabled j = true → j < machine.harts := by
    rw [slots]
    exact present
  have selected : i < table.rows.length := by rw [slots]; exact slot
  have sup := numbered_boot (GF := GF) table source valid protectedFields length_ok machine.ram clock enabled i
    bank platform.compatible.basePage platform.compatible.sizePage before (fun h => (fullSize h).elim) room existsOnBoard
    selected active xs
  have rst := numbered_reset (GF := GF) table source valid protectedFields length_ok machine.ram clock enabled i
    bank platform.compatible.basePage platform.compatible.sizePage before (fun h => (fullSize h).elim) room existsOnBoard
    selected active (by omega) xs
  rw [fw] at sup rst
  exact ⟨sup,rst⟩

/-- With a flexible address the exact threshold for this tree is
smaller. This also characterizes failure at every smaller page count,
for any selected enabled slot and any payload list. -/
theorem exact_sizes (clock : BitVec 32) (enabled : Nat → Bool) (xs : List (Payloads.Update dt8))
    (present : ∀ j < 8, enabled j = true → j < machine.harts)
    (i : Nat) (slot : i < 8) (active : enabled i = true) :
    BankResult (GF := GF) (tree clock enabled xs) machine.ram windowBytes i 0x494000 := by
  let hw := numbered machine.ram clock enabled
  let ids := activeSlots table.rows.length enabled
  have count : ids.length ≤ 8 := by
    simpa only [ids,activeSlots,List.length_range,slots] using
      (List.length_filter_le enabled (List.range table.rows.length))
  have read : hw.resources table.rows.length = ⟨machine.ram,ids⟩ :=
    numbered_resources _ _ _ (by rw [slots]; decide)
  have host : (hw.resources table.rows.length).Covered machine := by
    rw [read]
    refine ⟨Resources.namespace_iff.mpr ?_,Nat.le_refl _,Nat.le_refl _⟩
    intro j mem
    obtain ⟨inside,on⟩ := List.mem_filter.mp mem
    have bound := List.mem_range.mp inside
    rw [slots] at bound
    exact present j bound on
  have distinct : (hw.resources table.rows.length).ids.Nodup := by
    rw [read]
    exact List.nodup_range.filter _
  have on : i ∈ (hw.resources table.rows.length).ids := by
    rw [read]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by rw [slots]; exact slot),active⟩
  have base : machine.ram.base = 0x80000000 := Reset.StubWindow.base
  have before : machine.ram.base < Geometry.imageStart := by rw [base]; decide +kernel
  have space : SizeBoundApplies (hw.resources table.rows.length) dt8.size := by
    rw [read]
    exact .inr ((by decide +kernel : LowSpace 8 dt8.size).shorten count)
  have proof := hardware_bank (GF := GF) table source valid protectedFields hw space xs i host
    platform.compatible.basePage platform.compatible.sizePage before (fun h => (fullSize h).elim) distinct on
  have fw : Geometry.imageStart - hw.ram.base = windowBytes := by
    change Geometry.imageStart - machine.ram.base = _
    rw [base]
    decide +kernel
  have sizes : ∀ k ∈ List.range 9, Geometry.leastBytes 0x80000000 k dt8.size = 0x494000 := by
    decide +kernel
  have required : Geometry.leastBytes hw.ram.base (hw.resources table.rows.length).ids.length
      dt8.size = 0x494000 := by
    rw [read]
    change Geometry.leastBytes machine.ram.base ids.length dt8.size = _
    rw [base]
    exact sizes _ (List.mem_range.mpr (by omega))
  rw [required,fw] at proof
  exact proof

end M0.MemoryChecks
