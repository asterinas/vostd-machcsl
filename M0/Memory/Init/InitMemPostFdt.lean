import M0.Memory.Init.InitMemFdt
import M0.Boot.PostFdt.PostFdtRows
import M0.Boot.PostFdt.PostFdtBase

/-! Fresh stack areas used on return from the FDT constructor. The
existing spill slots and returned header are passed on separately. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode
open Rust.PostFdt

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def Rust.PostFdt.wordSlots (a : PAddr) (n : Nat) : Slots :=
  (List.range n).map fun i => (a + BitVec.ofNat 64 (8 * i), 8)

def Rust.PostFdt.stackSlots : Slots := wordSlots copyPA 7 ++ wordSlots savePA 9

def Image.postFdtLayoutOK [platform : Board] (img : Image) : Bool :=
  img.codeLayout rows && img.slotsLayout stackSlots

def FreeRAM.takePostFdt (r : FreeRAM) : FreeRAM := (r.takeRows rows).takeSlots stackSlots

def afterPostFdt : FreeRAM := afterFdt.takePostFdt

private theorem post_rows_free : afterFdt.rowsOK rows = true := by decide +kernel

private theorem post_stack_free :
    (afterFdt.takeRows rows).slotsOK stackSlots = true := by decide +kernel

section
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Image.stack_words (img : Image) (a : PAddr) (n : Nat) :
    img.slots (GF := GF) (wordSlots a n) =
      words a n (fun i => img.pte [] (a + BitVec.ofNat 64 (8 * i))) := by
  simp only [wordSlots, slots_map, words, Image.value, Image.pte, List.lookup_nil]

private theorem Image.post_slots (img : Image) :
    img.slots stackSlots ⊢@{IProp GF}
      words copyPA 7 (fun i => img.pte [] (copyPA + BitVec.ofNat 64 (8 * i))) ∗
      words savePA 9 (fun i => img.pte [] (savePA + BitVec.ofNat 64 (8 * i))) := by
  rw [← img.stack_words, ← img.stack_words]
  unfold slots stackSlots
  exact BigSepL.bigSepL_append.1

theorem Image.reserve_postFdt_from (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.postFdtLayoutOK = true) (r : FreeRAM)
    (hr : r.rowsOK rows = true := by decide +kernel)
    (hsafe : (r.takeRows rows).slotsOK stackSlots = true := by decide +kernel) :
    real.pool r.free ⊢@{IProp GF}
      |==> (Mapped.windows img rows ∗
        words copyPA 7 (fun i => img.pte [] (copyPA + BitVec.ofNat 64 (8 * i))) ∗
        words savePA 9 (fun i => img.pte [] (savePA + BitVec.ofNat 64 (8 * i))) ∗
        real.pool r.takePostFdt.free) := by
  simp only [postFdtLayoutOK, Bool.and_eq_true] at h
  have hc := img.reserve_code (GF := GF) hl r _ h.1 hr
  have hs := img.reserve_slots (GF := GF) hl _ _ h.2 hsafe
  unfold FreeRAM.takePostFdt
  iintro H
  imod hc $$ H with ⟨Hcode, H⟩
  icases hs $$ H with ⟨Hslots, H⟩
  icases img.post_slots $$ Hslots with ⟨Hcopy, Hsave⟩
  imodintro
  iframe Hcode Hcopy Hsave H

end

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Image.reserve_postFdt (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.postFdtLayoutOK = true) :
    real.pool afterFdt.free ⊢@{IProp GF}
      |==> (Mapped.windows img rows ∗
        words copyPA 7 (fun i => img.pte [] (copyPA + BitVec.ofNat 64 (8 * i))) ∗
        words savePA 9 (fun i => img.pte [] (savePA + BitVec.ofNat 64 (8 * i))) ∗
        real.pool afterPostFdt.free) :=
  img.reserve_postFdt_from hl h afterFdt post_rows_free post_stack_free

end M0
