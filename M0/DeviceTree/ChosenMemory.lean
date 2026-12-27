import M0.DeviceTree.ChosenCall
import M0.Memory.Init.InitMemParser

/-! Separate executable windows, stack and read-only ELF data from the
whole live device tree, even when the tree is above 4 GiB. -/

namespace M0.Runtime
open MachCSL Iris Iris.BI Iris.ProofMode M0.Mapped M0.Rust.PostFdt M0.Early

set_option maxHeartbeats 7000000
set_option maxRecDepth 65536

structure ChosenCode [platform : Board] (img : Image) : Prop extends OnceCode img where
  call : codeOK img Chosen.code = true
  layoutCall : img.codeLayout Chosen.code = true
  data : img.earlyLayoutOK = true

theorem ChosenCode.onBoard {source : Board} [platform : Board] [BootWindow] {img : Image}
    (h : @ChosenCode source img) : ChosenCode img := by
  obtain ⟨base, checked, layout, data⟩ := h
  exact ⟨OnceCode.onBoard base, checked, moveCode layout (by decide +kernel), data⟩

namespace Input

namespace KeepsBelow
variable {r s : FreeRAM} {limit : Nat}

theorem takeSlots (h : KeepsBelow r s limit) (slots : Slots) :
    KeepsBelow (r.takeSlots slots) (s.takeSlots slots) limit := by
  intro p n hp free
  simp only [FreeRAM.takeSlots, Bool.and_eq_true] at free ⊢
  exact ⟨h p n hp free.1, free.2⟩

theorem takeRange (h : KeepsBelow r s limit) (a : PAddr) (size : Nat) :
    KeepsBelow (r.takeRange a size) (s.takeRange a size) limit := by
  intro p n hp free
  simp only [FreeRAM.takeRange, Bool.and_eq_true] at free ⊢
  exact ⟨h p n hp free.1, free.2⟩

end KeepsBelow

def afterCall (r : FreeRAM) : FreeRAM :=
  ((r.takeRows Chosen.code).takeRange initStackPA initStackSize).takeRange initRoPA initRoSize

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)

theorem callFree {img : Image} (hc : Parser img) (fits : img.fits i.config = true) :
    let r := (onceRAM pa dt).takePostFdt
    r.rowsOK Chosen.code = true ∧
    (r.takeRows Chosen.code).allows initStackPA initStackSize = true ∧
    ((r.takeRows Chosen.code).takeRange initStackPA initStackSize).allows initRoPA initRoSize = true := by
  have h := ((i.keepImage hc fits).takeRows rows).takeSlots stackSlots
  have h' := h.takeRows Chosen.code
  have h'' := h'.takeRange initStackPA initStackSize
  exact ⟨h.rowsOK Chosen.code (by decide +kernel),
    h' initStackPA initStackSize (by decide +kernel) (by decide +kernel),
    h'' initRoPA initRoSize (by decide +kernel) (by decide +kernel)⟩

variable [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem takeBlock (img : Image) {real : BootImage} (hl : img.Loaded real)
    (r : FreeRAM) (a : PAddr) (n : Nat) {write : Bool}
    (layout : img.dataLayout a n write = true) (hf : r.allows a n = true)
    (inside : kernelWindow.contains a n := by decide +kernel) :
    real.pool r.free ⊢@{IProp GF}
      block a n (fun j => img.boot.byte (a.toNat + j)) ∗ real.pool (r.takeRange a n).free := by
  have hr := BootWindow.ram inside
  refine real.pool_bytes curCtx a _ n hr ?_ (r.sound hf) (fun _ hp => hp)
  intro j hj
  rw [(BootImage.ram_offset hr j hj).2]
  exact hl.data layout _ (by omega) (by omega)

theorem reserveCall (img : Image) (hc : ChosenCode img) (fits : img.fits i.config = true)
    (firmware : BootImage) :
    let real := i.initial img firmware
    let r := (onceRAM pa dt).takePostFdt
    real.pool r.free ⊢@{IProp GF} |==> (windows img Chosen.code ∗
      block initStackPA initStackSize (stackBytes img) ∗ block initRoPA initRoSize (roBytes img) ∗
      real.pool (afterCall r).free) := by
  have free := i.callFree hc.toParser fits
  have hl := i.loaded img firmware fits
  have data := hc.data
  simp only [Image.earlyLayoutOK, Bool.and_eq_true] at data
  have code := img.reserve_code (GF := GF) hl _ _ hc.layoutCall free.1
  have stack := takeBlock (GF := GF) img hl _ _ _ data.1 free.2.1
  have ro := takeBlock (GF := GF) img hl _ _ _ data.2 free.2.2
  dsimp only
  unfold afterCall stackBytes roBytes
  iintro H
  imod code $$ H with ⟨#Hcode, H⟩
  imodintro
  icases stack $$ H with ⟨Hs, H⟩
  icases ro $$ H with ⟨Hr, H⟩
  iframe Hcode Hs Hr H

end Input
end M0.Runtime
