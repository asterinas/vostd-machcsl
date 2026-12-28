import M0.Memory.Init.InitMemData
import M0.Boot.RustPrologue

/-! First Rust frame and the initial serial-port state. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2000000

def Rust.entrySlots : Slots := [((KA.stackTop - 0x8), 8), ((KA.stackTop - 0x80), 8), (serialPA, 4)]

/-- Check the stack and serial globals against writable segments and
read the actual port mode and lock bits from the ELF. -/
def Image.rustLayoutOK [platform : Board] (img : Image) : Bool :=
  img.codeLayout Rust.entryRows && img.slotsLayout Rust.entrySlots &&
    img.word Rust.serialPA.toNat == 2#32

def afterRust : FreeRAM :=
  (afterBss.takeRows Rust.entryRows).takeSlots Rust.entrySlots

private theorem rust_rows_free : afterBss.rowsOK Rust.entryRows = true := by
  decide +kernel

private theorem rust_data_free :
    (afterBss.takeRows Rust.entryRows).slotsOK Rust.entrySlots = true := by
  decide +kernel

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem Image.rust_slots (img : Image) (hp : img.word Rust.serialPA.toNat = 2#32) :
    img.slots Rust.entrySlots ⊢@{IProp GF}
      Rust.stack (img.pte [] (KA.stackTop - 0x8)) (img.pte [] (KA.stackTop - 0x80)) ∗ Rust.port 2 := by
  simp only [slots, Rust.entrySlots, Iris.Algebra.BigOpL.bigOpL_cons,
    Iris.Algebra.BigOpL.bigOpL_nil, BitVec.setWidth_eq, Rust.stack, Rust.port]
  rw [show img.value Rust.serialPA 4 = 2#32 from hp,
    show img.value (KA.stackTop - 0x8) 8 = img.pte [] (KA.stackTop - 0x8) by rfl,
    show img.value (KA.stackTop - 0x80) 8 = img.pte [] (KA.stackTop - 0x80) by rfl]
  iintro ⟨Hra, Hdtb, Hp, _⟩
  iframe Hra Hdtb Hp

/-- From the RAM left over after booking the boot path, reserve all
resources up to the first debug-console call and preserve the rest. -/
theorem Image.reserve_rustAt (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.rustLayoutOK = true) (r : FreeRAM) (hrows : r.rowsOK Rust.entryRows = true)
    (hslots : (r.takeRows Rust.entryRows).slotsOK Rust.entrySlots = true) :
    real.pool r.free ⊢@{IProp GF}
      |==> (Mapped.windows img Rust.entryRows ∗
        Rust.stack (img.pte [] (KA.stackTop - 0x8)) (img.pte [] (KA.stackTop - 0x80)) ∗
        Rust.port 2 ∗ real.pool ((r.takeRows Rust.entryRows).takeSlots Rust.entrySlots).free) := by
  simp only [rustLayoutOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hc, hs⟩, hp⟩ := h
  have hcode := img.reserve_code (GF := GF) hl r _ hc hrows
  have hdata := img.reserve_slots (GF := GF) hl (r.takeRows Rust.entryRows) _ hs hslots
  iintro H
  imod hcode $$ H with ⟨Hcode, H⟩
  icases hdata $$ H with ⟨Hslots, H⟩
  icases img.rust_slots hp $$ Hslots with ⟨Hstack, Hport⟩
  imodintro
  iframe Hcode Hstack Hport H

theorem Image.reserve_rust (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.rustLayoutOK = true) :
    real.pool bssSpare ⊢@{IProp GF}
      |==> (Mapped.windows img Rust.entryRows ∗
        Rust.stack (img.pte [] (KA.stackTop - 0x8)) (img.pte [] (KA.stackTop - 0x80)) ∗
        Rust.port 2 ∗ real.pool afterRust.free) :=
  img.reserve_rustAt hl h afterBss rust_rows_free rust_data_free

end M0
