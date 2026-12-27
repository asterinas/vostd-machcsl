import M0.Memory.Init.InitMemRust
import M0.Boot.Firmware.SbiRows
import M0.Boot.RustCall

/-! Kernel-side resources for the debug-console calls and the transfer
to the FDT constructor. Firmware text has its own physical allocation. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Rust.afterSlots : Slots := [(hartPA, 4)]

def Image.sbiLayoutOK [platform : Board] (img : Image) : Bool :=
  img.codeLayout Sbi.rows && img.codeLayout Rust.afterRows && img.slotsLayout Rust.afterSlots

def FreeRAM.takeSbi (r : FreeRAM) : FreeRAM :=
  ((r.takeRows Sbi.rows).takeRows Rust.afterRows).takeSlots Rust.afterSlots

def afterSbi := afterRust.takeSbi

private theorem sbi_rows_free : afterRust.rowsOK Sbi.rows = true := by decide +kernel

private theorem sbi_after_free :
    (afterRust.takeRows Sbi.rows).rowsOK Rust.afterRows = true := by decide +kernel

private theorem hart_free :
    ((afterRust.takeRows Sbi.rows).takeRows Rust.afterRows).slotsOK Rust.afterSlots = true := by
  decide +kernel

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Image.reserve_sbiAt (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.sbiLayoutOK = true) (r : FreeRAM)
    (rows : r.rowsOK Sbi.rows = true := by decide +kernel)
    (post : (r.takeRows Sbi.rows).rowsOK Rust.afterRows = true := by decide +kernel)
    (hart : ((r.takeRows Sbi.rows).takeRows Rust.afterRows).slotsOK Rust.afterSlots = true :=
      by decide +kernel) :
    real.pool r.free ⊢@{IProp GF}
      |==> (Mapped.windows img Sbi.rows ∗ Mapped.windows img Rust.afterRows ∗
        Rust.hartSlot (img.word Rust.hartPA.toNat) ∗ real.pool r.takeSbi.free) := by
  simp only [sbiLayoutOK, Bool.and_eq_true] at h
  obtain ⟨⟨hs, ha⟩, hd⟩ := h
  have hsbi := img.reserve_code (GF := GF) hl r _ hs rows
  have hafter := img.reserve_code (GF := GF) hl _ _ ha post
  have hdata := img.reserve_slots (GF := GF) hl _ _ hd hart
  simp only [slots, Rust.afterSlots, Iris.Algebra.BigOpL.bigOpL_cons,
    Iris.Algebra.BigOpL.bigOpL_nil, BitVec.setWidth_eq] at hdata
  rw [show img.value Rust.hartPA 4 = img.word Rust.hartPA.toNat by rfl] at hdata
  unfold FreeRAM.takeSbi Rust.afterSlots Rust.hartSlot
  iintro H
  imod hsbi $$ H with ⟨Hsbi, H⟩
  imod hafter $$ H with ⟨Hafter, H⟩
  icases hdata $$ H with ⟨⟨Hhart, _⟩, H⟩
  imodintro
  iframe Hsbi Hafter Hhart H

theorem Image.reserve_sbi (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.sbiLayoutOK = true) :
    real.pool afterRust.free ⊢@{IProp GF}
      |==> (Mapped.windows img Sbi.rows ∗ Mapped.windows img Rust.afterRows ∗
        Rust.hartSlot (img.word Rust.hartPA.toNat) ∗ real.pool afterSbi.free) :=
  img.reserve_sbiAt hl h afterRust sbi_rows_free sbi_after_free hart_free

end M0
