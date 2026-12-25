import M0.InitMemRust
import M0.SbiRows
import M0.RustCall

/-! Kernel-side resources for the debug-console calls and the transfer
to the FDT constructor. Firmware text has its own physical allocation. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Rust.afterSlots : Slots := [(hartPA, 4)]

def Image.sbiLayoutOK (img : Image) : Bool :=
  img.codeLayout Sbi.rows && img.codeLayout Rust.afterRows && img.slotsLayout Rust.afterSlots

def afterSbi : FreeRAM :=
  ((afterRust.takeRows Sbi.rows).takeRows Rust.afterRows).takeSlots Rust.afterSlots

private theorem sbi_rows_free : afterRust.rowsOK Sbi.rows = true := by decide +kernel

private theorem sbi_after_free :
    (afterRust.takeRows Sbi.rows).rowsOK Rust.afterRows = true := by decide +kernel

private theorem hart_free :
    ((afterRust.takeRows Sbi.rows).takeRows Rust.afterRows).slotsOK Rust.afterSlots = true := by
  decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Image.reserve_sbi (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.sbiLayoutOK = true) :
    real.pool afterRust.free ⊢@{IProp GF}
      |==> (Mapped.windows img Sbi.rows ∗ Mapped.windows img Rust.afterRows ∗
        Rust.hartSlot (img.word Rust.hartPA.toNat) ∗ real.pool afterSbi.free) := by
  simp only [sbiLayoutOK, Bool.and_eq_true] at h
  obtain ⟨⟨hs, ha⟩, hd⟩ := h
  have hsbi := img.reserve_code (GF := GF) hl afterRust _ hs sbi_rows_free
  have hafter := img.reserve_code (GF := GF) hl _ _ ha sbi_after_free
  have hdata := img.reserve_slots (GF := GF) hl _ _ hd hart_free
  simp only [slots, Rust.afterSlots, Iris.Algebra.BigOpL.bigOpL_cons,
    Iris.Algebra.BigOpL.bigOpL_nil, BitVec.setWidth_eq] at hdata
  rw [show img.value Rust.hartPA 4 = img.word Rust.hartPA.toNat by rfl] at hdata
  unfold afterSbi Rust.afterSlots Rust.hartSlot
  iintro H
  imod hsbi $$ H with ⟨Hsbi, H⟩
  imod hafter $$ H with ⟨Hafter, H⟩
  icases hdata $$ H with ⟨⟨Hhart, _⟩, H⟩
  imodintro
  iframe Hsbi Hafter Hhart H

end M0
