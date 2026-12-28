import M0.Memory.Init.InitMemSbi
import M0.DeviceTree.Parser.RustFdtRows

/-! Resources for the FDT constructor. Its output and callee spills are
ELF stack bytes. The input header belongs to the actual firmware image. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace Rust.Fdt

def fieldSlots : Slots := (List.range 10).map fun i => (fieldPA i, 4)

def initSlots : Slots :=
  ((KA.stackTop - 0x88), 8) :: ((KA.stackTop - 0x90), 8) :: ((KA.stackTop - 0x40), 8) :: ((KA.stackTop - 0x38), 8) :: fieldSlots

def initialWords (img : Image) : Words := fun i => img.word (fieldPA i).toNat

end Rust.Fdt

def Image.fdtLayoutOK [platform : Board] (img : Image) : Bool :=
  img.codeLayout Rust.Fdt.rows && img.slotsLayout Rust.Fdt.initSlots

def FreeRAM.takeParser (r : FreeRAM) : FreeRAM :=
  (r.takeRows Rust.Fdt.rows).takeSlots Rust.Fdt.initSlots

def afterFdt := afterSbi.takeParser.takeRange dtb 40

private theorem fdt_rows_free : afterSbi.rowsOK Rust.Fdt.rows = true := by decide +kernel

private theorem fdt_stack_free :
    (afterSbi.takeRows Rust.Fdt.rows).slotsOK Rust.Fdt.initSlots = true := by decide +kernel

private theorem fdt_header_free :
    ((afterSbi.takeRows Rust.Fdt.rows).takeSlots Rust.Fdt.initSlots).allows dtb 40 = true := by
  decide +kernel

section
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem Image.fdt_slots (img : Image) :
    img.slots Rust.Fdt.initSlots ⊢@{IProp GF}
      Rust.Fdt.spills (img.pte [] (KA.stackTop - 0x88)) (img.pte [] (KA.stackTop - 0x90)) ∗
      Rust.Fdt.result (img.pte [] (KA.stackTop - 0x40)) (img.pte [] (KA.stackTop - 0x38)) (Rust.Fdt.initialWords img) := by
  simp only [Rust.Fdt.initSlots, Rust.Fdt.fieldSlots, slots_cons, slots_map, Rust.Fdt.spills,
    Rust.Fdt.result, Rust.Fdt.fields, Rust.Fdt.initialWords, Image.value, MachCSL.Binary.Image.word,
    Image.pte, List.lookup_nil]
  iintro ⟨H0, H1, Hptr, Hlen, Hfields⟩
  iframe H0 H1 Hptr Hlen Hfields

private theorem firmware_header (real : BootImage) (r : FreeRAM) (blob : PAddr) (hr : inRam blob 40)
    (h : r.allows blob 40 = true) :
    real.pool r.free ⊢@{IProp GF}
      Rust.Fdt.headerAt blob (fun i => real.byte (blob.toNat + i)) ∗
      real.pool (r.takeRange blob 40).free := by
  exact real.pool_bytes curCtx blob (fun i => real.byte (blob.toNat + i)) 40 hr
    (fun i hi => congrArg real.byte (BootImage.ram_offset hr _ hi).2)
    (r.sound h) (fun _ hp => hp)

/-- The actual DTB input and all destination words are kept separate.
No header magic, size, or structural validity is assumed here. -/
theorem Image.reserve_fdtAt (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.fdtLayoutOK = true) (r : FreeRAM) (blob : PAddr) (hr : inRam blob 40)
    (free : r.takeParser.allows blob 40 = true)
    (rows : r.rowsOK Rust.Fdt.rows = true := by decide +kernel)
    (slots : (r.takeRows Rust.Fdt.rows).slotsOK Rust.Fdt.initSlots = true := by decide +kernel) :
    real.pool r.free ⊢@{IProp GF}
      |==> (Mapped.windows img Rust.Fdt.rows ∗
        Rust.Fdt.spills (img.pte [] (KA.stackTop - 0x88)) (img.pte [] (KA.stackTop - 0x90)) ∗
        Rust.Fdt.result (img.pte [] (KA.stackTop - 0x40)) (img.pte [] (KA.stackTop - 0x38)) (Rust.Fdt.initialWords img) ∗
        Rust.Fdt.headerAt blob (fun i => real.byte (blob.toNat + i)) ∗ real.pool (r.takeParser.takeRange blob 40).free) := by
  simp only [fdtLayoutOK, Bool.and_eq_true] at h
  have hc := img.reserve_code (GF := GF) hl r _ h.1 rows
  have hs := img.reserve_slots (GF := GF) hl _ _ h.2 slots
  have hh := firmware_header (GF := GF) real r.takeParser blob hr free
  unfold FreeRAM.takeParser at hh ⊢
  iintro H
  imod hc $$ H with ⟨Hcode, H⟩
  icases hs $$ H with ⟨Hslots, H⟩
  icases img.fdt_slots $$ Hslots with ⟨Hspills, Hresult⟩
  icases hh $$ H with ⟨Hhdr, H⟩
  imodintro
  iframe Hcode Hspills Hresult Hhdr H

end

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Image.reserve_fdt (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.fdtLayoutOK = true) :
    real.pool afterSbi.free ⊢@{IProp GF}
      |==> (Mapped.windows img Rust.Fdt.rows ∗
        Rust.Fdt.spills (img.pte [] (KA.stackTop - 0x88)) (img.pte [] (KA.stackTop - 0x90)) ∗
        Rust.Fdt.result (img.pte [] (KA.stackTop - 0x40)) (img.pte [] (KA.stackTop - 0x38)) (Rust.Fdt.initialWords img) ∗
        Rust.Fdt.headerBytes (fun i => real.byte (dtb.toNat + i)) ∗ real.pool afterFdt.free) :=
  img.reserve_fdtAt hl h afterSbi dtb (by decide) fdt_header_free fdt_rows_free fdt_stack_free

end M0
