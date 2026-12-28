import M0.Runtime.Geometry.Merge
import M0.Runtime.Geometry.Selection
import M0.Runtime.Geometry.Selection.Safety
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

/-- Bytes unavailable to the low allocator, including the portion
of RAM at or above 4 GiB even when the DTB is placed higher. -/
def reserved (b : BootConfig) :=
  imageEnd - b.ram.base + max b.dtbReserve (b.ram.limit - 2^32)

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
private def forLowMetadata (b : BootConfig) :=
  (64 * (reserved b + apBytes b.harts) + b.ram.base % 0x40000 + 62) / 63

/-- When a contiguous high span fits the descriptors, the low pool
only needs to cover the AP pointer table and the per-AP copies. -/
def forMetadata (b : BootConfig) :=
  if highRoom b then reserved b + apBytes b.harts else forLowMetadata b

/-- Compare only the low part of each usable span. The middle
candidate must beat the first strictly and may tie the last. -/
def forSelection (b : BootConfig) :=
  reserved b + max (imageStart - b.ram.base + 1)
    (b.dtbReserve - (b.ram.limit - 2^32) - RegionLayout.pageBytes b.dtbBytes)

/-- Reject placements outside the bootstrap linear map. The advertised
bank may extend beyond the map since boot only needs to read the DTB. -/
def minimum (b : BootConfig) :=
  if b.dtbStart + b.dtbBytes ≤ 2^39 then max (forMetadata b) (forSelection b)
  else b.ram.size + 1

/-- The prefix up to the AP caller needs the selected low pool for
the pointer table. It does not require all CPU-local copies to be low.
The old cost bound remains the default for the full descriptor path. -/
abbrev capacityFor (b : BootConfig) : Bool → Prop
  | false => minimum b ≤ b.ram.size
  | true => copiesStart b ≤ 2^32 ∧ metaStart b ≤ b.dtbStart ∧
      forSelection b ≤ b.ram.size ∧ b.dtbStart + b.dtbBytes ≤ 2^39

structure Suitable (b : BootConfig) (spill : Bool := false) : Prop where
  before : b.ram.base < imageStart
  after : b.dtbBytes + 4096 ≤ b.dtbReserve
  capacity : capacityFor b spill

variable {allowSpill : Bool}

instance (b : BootConfig) : Decidable (Suitable b allowSpill) := by
  letI : Decidable (capacityFor b allowSpill) := by cases allowSpill <;> unfold capacityFor <;> infer_instance
  exact decidable_of_iff (b.ram.base < imageStart ∧ b.dtbBytes + 4096 ≤ b.dtbReserve ∧
    capacityFor b allowSpill) (by constructor <;> rintro ⟨a,c,d⟩ <;> exact ⟨a,c,d⟩)

variable {b : BootConfig}

theorem pageCount (hb : b.Valid) :
    FrameMeta.pageCount b.ram = (b.ram.size + b.ram.base % 0x40000 + 0x3ffff) / 0x40000 := by
  have hs := hb.sizePage
  have ha := hb.basePage
  unfold FrameMeta.pageCount FrameMeta.frameCount FrameMeta.trackedBase RamBank.limit
  omega

/-- Inverting the metadata cost gives an exact lower bound in bytes.
This is valid even if the bank starts in the middle of a frame group. -/
private theorem lowRoom_iff (hb : b.Valid) (before : b.ram.base < imageStart) :
    lowRoom b ↔ forLowMetadata b ≤ b.ram.size := by
  have hs := hb.sizePage
  have ha := hb.basePage
  have hr := hb.aligned
  have hk := linked.1
  have hp := linked.2.2
  have hq : apBytes b.harts % 4096 = 0 := Nat.mul_mod_left _ _
  have he : metaStart b = imageEnd + apBytes b.harts := by
    rw [apBytes_eq, metaStart, copyStart, copiesStart, Nat.add_assoc]
    rfl
  have clipped : min b.dtbStart (2^32) =
      b.ram.limit - max b.dtbReserve (b.ram.limit - 2^32) := by
    unfold BootConfig.dtbStart
    omega
  have page : max b.dtbReserve (b.ram.limit - 2^32) % 4096 = 0 := by
    unfold RamBank.limit
    omega
  rw [lowRoom,he,FrameMeta.bytesFor,pageCount hb,clipped]
  unfold forLowMetadata reserved
  generalize max b.dtbReserve (b.ram.limit - 2^32) = cap at page ⊢
  unfold RamBank.limit
  omega

theorem room_iff (hb : b.Valid) (before : b.ram.base < imageStart) :
    room b ↔ forMetadata b ≤ b.ram.size := by
  rw [forMetadata]
  split
  · rename_i high
    have endAfter := linked.1
    have he : metaStart b = imageEnd + apBytes b.harts := by
      rw [apBytes_eq,metaStart,copyStart,copiesStart,Nat.add_assoc]
      rfl
    rw [room,he]
    simp only [high,or_true,and_true]
    unfold reserved BootConfig.dtbStart RamBank.limit
    omega
  rename_i no
  rw [← lowRoom_iff hb before]
  exact ⟨fun h => h.2.resolve_right no,lowRoom.room⟩

theorem minimum_iff : minimum b ≤ b.ram.size ↔
    forMetadata b ≤ b.ram.size ∧ forSelection b ≤ b.ram.size ∧ b.dtbStart + b.dtbBytes ≤ 2^39 := by
  unfold minimum
  split <;> omega

theorem Suitable.room (h : Suitable b) (hb : b.Valid) : Runtime.room b :=
  (room_iff hb h.before).2 (minimum_iff.mp h.capacity).1

theorem Suitable.selection (h : Suitable b allowSpill) :
    forSelection b ≤ b.ram.size ∧ b.dtbStart + b.dtbBytes ≤ 2^39 := by
  cases allowSpill
  · exact (minimum_iff.mp h.capacity).2
  exact h.capacity.2.2

theorem Suitable.mapped (h : Suitable b allowSpill) : b.dtbStart + b.dtbBytes ≤ 2^39 :=
  h.selection.2

theorem Suitable.beforeDtb (h : Suitable b allowSpill) (hb : b.Valid) :
    metaStart b ≤ b.dtbStart := by
  cases allowSpill
  · exact (h.room hb).dtb
  exact h.capacity.2.1

theorem Suitable.layout (h : Suitable b allowSpill) (hb : b.Valid) (positive : 0 < b.ram.base) :
    (layoutFor b).Valid := by
  have hs := hb.sizePage
  have ha := hb.basePage
  have hh := hb.header
  have hr := hb.aligned
  have hf := h.after
  have he : imageEnd < b.dtbStart := by
    have hc := h.selection.1
    have low : imageEnd - b.ram.base + b.dtbReserve + 1 ≤ forSelection b := by
      unfold forSelection reserved
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_max_left ..) _)
        (Nat.le_trans (Nat.le_add_left ..) (Nat.le_max_left ..))
    have enough := Nat.le_trans low hc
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

theorem Suitable.prefer (h : Suitable b allowSpill) : Prefer (layoutFor b) := by
  have hc := h.selection.1
  unfold forSelection reserved at hc
  change imageEnd < 2^32 ∧ imageStart - b.ram.base < min b.dtbStart (2^32) - imageEnd ∧
    min b.ram.limit (2^32) - (b.dtbStart + RegionLayout.pageBytes b.dtbBytes) ≤
      min b.dtbStart (2^32) - imageEnd
  unfold BootConfig.dtbStart
  unfold RamBank.limit at hc ⊢
  omega

/-- Both bounds follow from the generic scan and the producer's selected endpoints. -/
theorem Prefer.largest {l : RegionLayout} (h : Prefer l) (v : l.Valid) :
    ∀ x ∈ l.regions, x.tag = 8 →
      lowBytes x ≤ (Pools.lowEnd l).toNat - l.main.start.toNat ∧
      Selection.highBytes x ≤ (Pools.highEnd l).toNat - (Pools.highStart l).toNat := by
  have rows := Selection.soundRows (FrameMeta.Extrema.ofPartition v.partition v.top)
  have e := (Selection.specialize v h).2
  have b := Selection.Winners.maxima (s := Selection.vacant)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ rows (Selection.answer l).low (Selection.answer l).high
  rw [e] at b
  exact (b.mp ⟨Nat.le_refl _,Nat.le_refl _⟩).2

theorem Suitable.mergeOK {b : BootConfig} (h : Suitable b allowSpill) (hb : b.Valid)
    (positive : 0 < b.ram.base) : Merge.MergeOK b :=
  Normalize.mergeOK (h.layout hb positive)

theorem Suitable.selectOK {b : BootConfig} (h : Suitable b allowSpill) (hb : b.Valid)
    (positive : 0 < b.ram.base) : Selection.SelectOK (layoutFor b) :=
  Selection.selectOK (h.layout hb positive) h.prefer

end M0.Runtime.Geometry

namespace M0.Runtime.Input
open MachCSL M0.Regions.Normalize M0.Runtime.Geometry

variable {allowSpill : Bool}

theorem mappedOfSuitable {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (h : Geometry.Suitable i.config allowSpill) : pa.toNat + dt.size ≤ 2^39 := by
  have hb : i.config.Valid := i.supported.valid
  rw [← i.address,hb.dtb_toNat]
  exact h.mapped

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem validLayout (h : Suitable i.config allowSpill) : (layoutFor i.config).Valid :=
  h.layout i.supported.valid
    (Nat.lt_of_lt_of_le (show 0 < devBound by decide)
      (Nat.le_trans platform.compatible.aboveDevices i.supported.bank.1))

theorem geometryFits {img : Image} (h : Suitable i.config allowSpill)
    (data : Tail.layout img = true) (fits : img.fits i.config = true) :
    i.tailOK img = true :=
  i.tailFitsBefore data fits (h.beforeDtb i.supported.valid)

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
