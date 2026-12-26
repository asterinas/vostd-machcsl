import M0.Runtime.TailMemoryBudget
import M0.Runtime.TailResult

/-! Size the bank before executing the kernel. The bound accounts for
the rounded AP pointer table, one local page per AP and the metadata
for the whole advertised bank. It does not contain a trace predicate. -/

namespace M0.Runtime.Geometry
open MachCSL M0.Regions.Normalize M0.Processors

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

def imageStart := KA.linked.physBase.toNat
def imageEnd := imageStart + RegionLayout.pageBytes kernelBytes.toNat

private theorem linked : imageStart < imageEnd ∧ imageStart % 4096 = 0 ∧ imageEnd % 4096 = 0 := by
  decide +kernel

def reserved (b : BootConfig) := imageEnd - b.ram.base + b.dtbReserve

/-- One table page holds 512 physical pointers. There is no allocation
for either the table or a local copy on a single-hart boot. -/
def apBytes (n : Nat) := ((n - 1) + ((n - 1) + 511) / 512) * 4096

theorem apBytes_eq (n : Nat) :
    apBytes n = Request.bytesFor n + (n - 1) * localBytes := by
  unfold apBytes Request.bytesFor
  rw [template.2]
  omega

/-- One metadata page describes 64 physical pages. The leading partial
group counts since the kernel rounds the tracked base down to 256 KiB. -/
def forMetadata (b : BootConfig) :=
  (64 * (reserved b + apBytes b.harts) + b.ram.base % 0x40000 + 62) / 63

/-- The middle candidate must beat the first usable span strictly.
Ties against the final span preserve the selection of the middle one. -/
def forSelection (b : BootConfig) :=
  reserved b + max (imageStart - b.ram.base + 1)
    (b.dtbReserve - RegionLayout.pageBytes b.dtbBytes)

def minimum (b : BootConfig) := max (forMetadata b) (forSelection b)

/-- The six-record path requires space before the image and one full
page after the page-rounded DTB. -/
structure Suitable (b : BootConfig) : Prop where
  before : b.ram.base < imageStart
  after : b.dtbBytes + 4096 ≤ b.dtbReserve
  capacity : minimum b ≤ b.ram.size

instance (b : BootConfig) : Decidable (Suitable b) :=
  decidable_of_iff (b.ram.base < imageStart ∧ b.dtbBytes + 4096 ≤ b.dtbReserve ∧
    minimum b ≤ b.ram.size) (by constructor <;> rintro ⟨a,c,d⟩ <;> exact ⟨a,c,d⟩)

variable {b : BootConfig}

theorem pageCount (hb : b.Valid) :
    FrameMeta.pageCount b.ram = (b.ram.size + b.ram.base % 0x40000 + 0x3ffff) / 0x40000 := by
  have hs := hb.sizePage
  have ha := hb.basePage
  unfold FrameMeta.pageCount FrameMeta.frameCount FrameMeta.trackedBase RamBank.limit
  omega

/-- Inverting the metadata cost gives an exact lower bound in bytes.
This is valid even if the bank starts in the middle of a frame group. -/
theorem room_iff (hb : b.Valid) (before : b.ram.base < imageStart) :
    room b ↔ forMetadata b ≤ b.ram.size := by
  have hs := hb.sizePage
  have ha := hb.basePage
  have hr := hb.aligned
  have hk := linked.1
  have hp := linked.2.2
  have hq : apBytes b.harts % 4096 = 0 := Nat.mul_mod_left _ _
  have he : metaStart b = imageEnd + apBytes b.harts := by
    rw [apBytes_eq, metaStart, copyStart, copiesStart, Nat.add_assoc]
    rfl
  rw [room,he,FrameMeta.bytesFor,pageCount hb]
  unfold forMetadata reserved BootConfig.dtbStart RamBank.limit
  omega

theorem Suitable.room (h : Suitable b) (hb : b.Valid) : Runtime.room b :=
  (room_iff hb h.before).2 (Nat.le_trans (Nat.le_max_left ..) h.capacity)

theorem Suitable.layout (h : Suitable b) (hb : b.Valid) (positive : 0 < b.ram.base) :
    (layoutFor b).Valid := by
  have hs := hb.sizePage
  have ha := hb.basePage
  have hh := hb.header
  have hr := hb.aligned
  have hf := h.after
  have he : imageEnd < b.dtbStart := by
    have hc : forSelection b ≤ b.ram.size := Nat.le_trans (Nat.le_max_right ..) h.capacity
    have hl : imageStart - b.ram.base + 1 ≤ max (imageStart - b.ram.base + 1)
        (b.dtbReserve - RegionLayout.pageBytes b.dtbBytes) := Nat.le_max_left ..
    unfold forSelection reserved at hc
    unfold BootConfig.dtbStart RamBank.limit
    omega
  refine ⟨positive,h.before,linked.1,he,?_,?_,hb.top,ha,linked.2.1,linked.2.2,?_,?_,?_⟩
  · change b.dtbStart < b.dtbStart + RegionLayout.pageBytes b.dtbBytes
    unfold RegionLayout.pageBytes
    omega
  · change b.dtbStart + RegionLayout.pageBytes b.dtbBytes < b.ram.limit
    unfold BootConfig.dtbStart at he ⊢
    unfold RegionLayout.pageBytes
    omega
  · change b.dtbStart % 4096 = 0
    unfold BootConfig.dtbStart RamBank.limit
    omega
  · change (b.dtbStart + RegionLayout.pageBytes b.dtbBytes) % 4096 = 0
    unfold RegionLayout.pageBytes BootConfig.dtbStart RamBank.limit
    omega
  · change b.ram.limit % 4096 = 0
    unfold RamBank.limit
    omega

def Prefer (l : RegionLayout) : Prop :=
  l.kernelStart - l.ram.base < l.dtbStart - l.kernelEnd ∧
  l.ram.limit - l.dtbEnd ≤ l.dtbStart - l.kernelEnd

theorem Suitable.prefer (h : Suitable b) : Prefer (layoutFor b) := by
  have hc : forSelection b ≤ b.ram.size := Nat.le_trans (Nat.le_max_right ..) h.capacity
  unfold forSelection reserved at hc
  change imageStart - b.ram.base < b.dtbStart - imageEnd ∧
    b.ram.limit - (b.dtbStart + RegionLayout.pageBytes b.dtbBytes) ≤ b.dtbStart - imageEnd
  unfold BootConfig.dtbStart RamBank.limit
  omega

theorem Prefer.largest {l : RegionLayout} (h : Prefer l) (v : l.Valid) :
    ∀ x ∈ l.regions, x.tag = 8 → x.size.toNat ≤ l.main.size.toNat :=
  v.largest (Nat.le_of_lt h.1) h.2

end M0.Runtime.Geometry

namespace M0.Runtime.Input
open MachCSL M0.Regions.Normalize M0.Runtime.Geometry

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem validLayout (h : Suitable i.config) : (layoutFor i.config).Valid :=
  h.layout i.supported.valid
    (Nat.lt_of_lt_of_le (show 0 < devBound by decide)
      (Nat.le_trans platform.compatible.aboveDevices i.supported.bank.1))

theorem geometryFits {img : Image} (h : Suitable i.config)
    (data : Tail.layout img = true) (fits : img.fits i.config = true) :
    i.tailOK img = true :=
  i.tailFits data fits (h.room i.supported.valid)

/-- The only remaining checks are observations about registers and bytes.
Validity, capacity, representable hart count and the ID bound all follow
from the raw FDT input and the bank size. -/
theorem reportFields (h : Suitable i.config) (k : Fin i.config.harts) (s : Early.State) :
    reportFor i.config (i.hart k).val s = true ↔
      FrameMeta.arguments s.regs i.config ∧ Report.Stack i.config s.mem ∧
      Report.Published i.config s.mem ∧ Report.Regions i.config s.mem ∧
      Report.Allocator i.config s.mem ∧ Report.Copies i.config s.mem ∧
      Report.Word s.mem Rust.hartPA 4 (BitVec.ofNat 32 (i.hart k).val) := by
  simp only [reportFor, Bool.and_eq_true, decide_eq_true_eq, report_iff]
  constructor
  · rintro ⟨⟨p,_⟩,id⟩
    exact ⟨p.arguments,p.stack,p.published,p.regions,p.allocator,p.copies,id⟩
  · rintro ⟨args,stack,init,table,alloc,copies,id⟩
    exact ⟨⟨⟨i.count,h.room i.supported.valid,i.validLayout h,args,stack,init,table,alloc,copies⟩,
      i.hartId_bound k⟩,id⟩

end M0.Runtime.Input
