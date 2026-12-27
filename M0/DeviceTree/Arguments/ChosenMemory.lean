import M0.Runtime.Early.EarlyPath
import M0.Boot.Firmware.Reset

/-! Allocate the parser stack, ELF constants, remaining DTB and persistent
instruction windows from the unused part of the same reset image.
Checking a few enclosing ranges avoids a quadratic comparison between
every prior instruction and every parser instruction. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def chosenPCs : List Addr :=
  fdtPCs ++ Rust.PostFdt.rows.map Prod.fst ++ chosenRows.map Prod.fst

theorem chosen_count : chosenPCs.length = 1342 ∧ chosenPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

def encloses (region : PAddr × Nat) (pc : PAddr) : Bool :=
  region.1.toNat ≤ pc.toNat && pc.toNat + 4 ≤ region.1.toNat + region.2

theorem FreeRAM.covered (r : FreeRAM) (regions : Slots) (pcs : List PAddr)
    (hf : regions.all (fun q => r.allows q.1 q.2) = true)
    (hc : pcs.all (fun a => regions.any (fun q => encloses q a)) = true) :
    ∀ a ∈ pcs, available r.free a 4 := by
  intro a ha
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc a ha)
  simp only [encloses, Bool.and_eq_true, decide_eq_true_eq] at he
  intro p hlo hhi
  exact r.sound (List.all_eq_true.mp hf q hq) p (by omega) (by omega)

namespace Reset

def parserRAM := free.takePostFdt.takeEarly

def regions : Slots := [((KA.highPA KA.infoSlow + 0x96), 0x3a), ((KA.highPA KA.strAtOffset), 0x2a4), ((KA.highPA KA.nodeProperty), 0x5d06)]

theorem chosen_free : ∀ a ∈ Mapped.pcs chosenRows, available parserRAM.free a 4 :=
  parserRAM.covered regions _ (by decide +kernel) (by decide +kernel)

structure ChosenInput (img : Image) (data : Rust.Fdt.Header) : Prop where
  header : headerOK data = true
  input : inputOK (roBytes img) (fun i => data (40 + i)) = true
  code : codeOK img chosenRows = true
  layout : img.codeLayout chosenRows = true
  early : img.earlyLayoutOK = true

def remaining := parserRAM.takeRows chosenRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def rest (img : Image) (data : Rust.Fdt.Header) : IProp GF := iprop%
  block (dtb + BitVec.ofNat 64 M0.bootConfig.dtbBytes) (dtbCapacity - M0.bootConfig.dtbBytes)
    (deviceBytes (boot img data) M0.bootConfig.dtbBytes) ∗ (boot img data).pool remaining.free

theorem chosen_memory (img : Image) (data : Rust.Fdt.Header)
    (hfit : img.fits = true) (h : ChosenInput img data) :
    (boot img data).pool free.takePostFdt.free ⊢@{IProp GF} |==> (
      windows img chosenRows ∗
      block initStackPA initStackSize (stackBytes img) ∗
      block initRoPA initRoSize (roBytes img) ∗
      block (dtb + 40) (M0.bootConfig.dtbBytes - 40) (fun i => data (40 + i)) ∗ rest img data) := by
  have hl : img.Loaded (boot img data) := loaded img hfit (img.withDtb_loaded hfit data)
  have hs := img.reserve_early_from (GF := GF) hl h.early M0.bootConfig.dtbBytes (by decide) (by decide)
    free.takePostFdt
  have he : deviceBytes (boot img data) 40 = fun i => data (40 + i) := by
    funext i
    simp only [deviceBytes, boot, dtb_byte, Image.withDtb_byte]
  rw [he] at hs
  have hp := img.pool_mapped (GF := GF) hl chosenRows h.layout chosen_free
  unfold parserRAM at hp
  unfold rest remaining parserRAM
  rw [show (free.takePostFdt.takeEarly.takeRows chosenRows).free =
    afterRows free.takePostFdt.takeEarly.free chosenRows by rfl]
  iintro H
  icases hs $$ H with ⟨Hs, Hr, Hd, Ht, H⟩
  imod hp $$ H with ⟨Hw, H⟩
  imodintro
  iframe Hw Hs Hr Ht H
  iexact Hd

end Reset
end M0
