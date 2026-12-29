import M0.Memory.Init.InitMemPostFdt
import M0.Memory.Init.InitMemZero

/-! The lower boot stack, read-only ELF data and the part of the DTB
following its header. Keep the physical ranges separate from the code
resources for individual parser paths. -/

namespace M0
open MachCSL Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Early

def initStackPA : PAddr := (KA.stackTop - 0x4000)
def initStackSize : Nat := 0x3f28
def initRoPA : PAddr := (KA.highPA KA.roStart)
def initRoSize : Nat := 0xab03
def dtbCapacity : Nat := bootConfig.dtbReserve

def stackBytes (img : Image) : Bytes := fun i => img.boot.byte (initStackPA.toNat + i)
def roBytes (img : Image) : Bytes := fun i => img.boot.byte (initRoPA.toNat + i)
def deviceBytes (real : BootImage) (offset : Nat) : Bytes :=
  fun i => real.byte (dtb.toNat + (offset + i))

end Early
open Early

def Image.earlyLayoutOK (img : Image) : Bool :=
  img.dataLayout initStackPA initStackSize true && img.dataLayout initRoPA initRoSize false

def FreeRAM.takeEarly (r : FreeRAM) : FreeRAM :=
  ((r.takeRange initStackPA initStackSize).takeRange initRoPA initRoSize).takeRange
    (dtb + 40) (dtbCapacity - 40)

def afterEarly : FreeRAM := afterPostFdt.takeEarly

private theorem stack_free :
    afterPostFdt.allows initStackPA initStackSize = true := by decide +kernel

private theorem ro_free :
    (afterPostFdt.takeRange initStackPA initStackSize).allows initRoPA initRoSize = true := by
  decide +kernel

private theorem dtb_free :
    ((afterPostFdt.takeRange initStackPA initStackSize).takeRange initRoPA initRoSize).allows
      (dtb + 40) (dtbCapacity - 40) = true := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Extract a contiguous range from the real image. The requested byte
function is justified only on the owned interval. -/
theorem FreeRAM.reserve_block (r : FreeRAM) (real : BootImage) (a : PAddr)
    (n : Nat) (vs : Bytes) (hr : inRam a n) (hf : r.allows a n = true)
    (hv : ∀ i < n, real.byte (a.toNat + i) = vs i) :
    real.pool r.free ⊢@{IProp GF}
      block a n vs ∗ real.pool (r.takeRange a n).free := by
  refine real.pool_bytes curCtx a vs n hr ?_ (r.sound hf) (fun _ hp => hp)
  intro i hi
  rw [(BootImage.ram_offset hr i hi).2]
  exact hv i hi

theorem Image.reserve_block (img : Image) {real : BootImage} (hl : img.Loaded real)
    (r : FreeRAM) (a : PAddr) (n : Nat) {write : Bool}
    (h : img.dataLayout a n write = true) (hr : inRam a n) (hf : r.allows a n = true) :
    real.pool r.free ⊢@{IProp GF}
      block a n (fun i => img.boot.byte (a.toNat + i)) ∗ real.pool (r.takeRange a n).free :=
  r.reserve_block real a n _ hr hf (fun i hi => hl.data h _ (by omega) (by omega))

/-- Split the firmware reservation according to the size field. A bound
on the actual object's length is separate from the parser's header tests. -/
theorem Early.split_dtb (real : BootImage) (len : Nat) (lo : 40 ≤ len) (hi : len ≤ dtbCapacity) :
    block (GF := GF) (dtb + 40) (dtbCapacity - 40) (deviceBytes real 40) ⊢
      block (dtb + 40) (len - 40) (deviceBytes real 40) ∗
      block (dtb + BitVec.ofNat 64 len) (dtbCapacity - len) (deviceBytes real len) := by
  have hs := (block_split (GF := GF) (dtb + 40) (len - 40) (dtbCapacity - len)
    (deviceBytes real 40)).1
  have he : dtb + 40 + BitVec.ofNat 64 (len - 40) = dtb + BitVec.ofNat 64 len := by
    change dtb + BitVec.ofNat 64 40 + _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]
  have hv : (fun i => deviceBytes real 40 (len - 40 + i)) = deviceBytes real len := by
    funext i
    simp only [deviceBytes, ← Nat.add_assoc, show dtb.toNat + 40 + (len - 40) = dtb.toNat + len by omega]
  rw [he, hv, show len - 40 + (dtbCapacity - len) = dtbCapacity - 40 by omega] at hs
  exact hs

/-- The remaining stack, ELF data, and firmware data can all be owned
simultaneously. The header's forty bytes were claimed by the constructor.
Bytes after the live DTB remain separately owned. -/
theorem Image.reserve_early_from (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.earlyLayoutOK = true) (len : Nat) (lo : 40 ≤ len) (hi : len ≤ dtbCapacity)
    (r : FreeRAM) (hstack : r.allows initStackPA initStackSize = true := by decide +kernel)
    (hro : (r.takeRange initStackPA initStackSize).allows initRoPA initRoSize = true := by decide +kernel)
    (hdtb : ((r.takeRange initStackPA initStackSize).takeRange initRoPA initRoSize).allows
      (dtb + 40) (dtbCapacity - 40) = true := by decide +kernel) :
    real.pool r.free ⊢@{IProp GF}
      block initStackPA initStackSize (stackBytes img) ∗ block initRoPA initRoSize (roBytes img) ∗
      block (dtb + 40) (len - 40) (deviceBytes real 40) ∗
      block (dtb + BitVec.ofNat 64 len) (dtbCapacity - len) (deviceBytes real len) ∗
      real.pool r.takeEarly.free := by
  simp only [earlyLayoutOK, Bool.and_eq_true] at h
  have hs := img.reserve_block (GF := GF) hl r _ _ h.1 (by decide +kernel) hstack
  have hr := img.reserve_block (GF := GF) hl _ _ _ h.2 (by decide +kernel) hro
  have hd := FreeRAM.reserve_block (GF := GF) _ real (dtb + 40) (dtbCapacity - 40)
    (deviceBytes real 40) (by decide +kernel) hdtb (by
      intro i _
      unfold deviceBytes
      rw [show (dtb + 40).toNat = dtb.toNat + 40 by decide +kernel, Nat.add_assoc])
  unfold FreeRAM.takeEarly stackBytes roBytes
  iintro H
  icases hs $$ H with ⟨Hs, H⟩
  icases hr $$ H with ⟨Hr, H⟩
  icases hd $$ H with ⟨Hd, H⟩
  icases split_dtb real len lo hi $$ Hd with ⟨Hdtb, Hrest⟩
  iframe Hs Hr Hdtb Hrest H

theorem Image.reserve_early (img : Image) {real : BootImage} (hl : img.Loaded real)
    (h : img.earlyLayoutOK = true) (len : Nat) (lo : 40 ≤ len) (hi : len ≤ dtbCapacity) :
    real.pool afterPostFdt.free ⊢@{IProp GF}
      block initStackPA initStackSize (stackBytes img) ∗ block initRoPA initRoSize (roBytes img) ∗
      block (dtb + 40) (len - 40) (deviceBytes real 40) ∗
      block (dtb + BitVec.ofNat 64 len) (dtbCapacity - len) (deviceBytes real len) ∗
      real.pool afterEarly.free :=
  img.reserve_early_from hl h len lo hi afterPostFdt stack_free ro_free dtb_free

/-- The memcpy source is exactly the space between the lower stack and
the temporary chosen-node result. This applies to the *updated* stack. -/
theorem Early.split_info_stack (vs : Bytes) :
    block (GF := GF) initStackPA initStackSize vs ⊢
      block (KA.stackTop - 0x4000) 0xe80 vs ∗
      block (KA.stackTop - 0x3180) 0x3070 (fun i => vs (0xe80 + i)) ∗
      block (KA.stackTop - 0x110) 0x38 (fun i => vs (0x3ef0 + i)) := by
  have hs := (block_split (GF := GF) (KA.stackTop - 0x4000) 0xe80 (0x3070 + 0x38) vs).1
  have ht := (block_split (GF := GF) (KA.stackTop - 0x3180) 0x3070 0x38 (fun i => vs (0xe80 + i))).1
  simp only [← Nat.add_assoc, Nat.reduceAdd] at ht
  exact hs.trans (sep_mono_right ht)

namespace Bss
open Rust.PostFdt

/-- BSS still held after allocating the destination of the early
boot information copy. -/
def afterInfo : IProp GF := iprop%
  zeroRange startPA globalPA ∗ zeroRange (oncePA + 4) (KA.highPA KA.earlyInfo) ∗ zeroRange (earlyPA + 4) endPA

theorem split_info :
    afterGlobals (GF := GF) ⊢ block (KA.highPA KA.earlyInfo) 0x3070 (fun _ => 0) ∗ afterInfo := by
  have hd : zeroRange (GF := GF) (KA.highPA KA.earlyInfo) earlyPA = block (KA.highPA KA.earlyInfo) 0x3070 (fun _ => 0) := by
    rw [zeroRange, show earlyPA.toNat - ((KA.highPA KA.earlyInfo) : PAddr).toNat = 0x3070 by decide +kernel]
  unfold afterGlobals afterInfo
  iintro ⟨Hbefore, Hmiddle, Hafter⟩
  icases zero_split (oncePA + 4) (KA.highPA KA.earlyInfo) earlyPA $$ Hmiddle with ⟨Hmid, Hdst⟩
  rw [← hd]
  iframe Hdst Hbefore Hmid Hafter

end Bss
end M0
