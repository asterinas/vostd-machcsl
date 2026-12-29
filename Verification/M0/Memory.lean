import M0.DeviceTree.Capacity
import M0.Safety.Hardware
import M0.Boot.Firmware.Encode
import Verification.M0.Image

/-! Size the visible RAM for the linked image and a 2 MiB firmware
window. A single proof covers all page-aligned bank sizes above the
computed threshold, including banks extending beyond the linear map. -/
namespace M0.FileChecks
open M0.Regions.Normalize MachCSL M0.Runtime M0.Runtime.Reloc Family Geometry DtbPlacement
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def windowBytes : Nat := 2^21

/-- A sufficient bound, rounded to a page. The first term leaves a
large enough gap before the DTB for the selected low span to win.
The second covers the AP table, local copies and frame metadata. -/
private def threshold (base gap entryEnd arena : Nat) :=
  let low := entryEnd - base + 2 * gap + 1
  let used := arena - base + gap
  let descriptors := (64 * used + rounding base + 62) / 63
  RegionLayout.pageBytes (max low descriptors)

def bootBytes (n : Nat) := threshold devBound windowBytes imageEnd (arenaEnd n)

private theorem threshold_spec {base gap e a : Nat} (endp : e + 2 * gap + 1 ≤ 2^32) :
    e + gap + 1 ≤ min (base + threshold base gap e a) (2^32) - gap ∧
    64 * (a + gap) + rounding base ≤ 63 * (base + threshold base gap e a) + base := by
  dsimp only [threshold,RegionLayout.pageBytes]
  constructor <;> omega

private theorem linked_range {n : Nat} (pos : 0 < n)
    (fits : 40 + 5 * n + 4096 ≤ windowBytes) :
    RamRange image devBound (bootBytes n) n windowBytes windowBytes := by
  let first := min (devBound + bootBytes n) (2^32) - windowBytes
  have active : n ≤ (windowBytes - 4096 - 40) / 5 := by omega
  have mono : arenaEnd n ≤ arenaEnd ((windowBytes - 4096 - 40) / 5) :=
    Nat.add_le_add_left (apBytes_mono active) _
  have cap : arenaEnd ((windowBytes - 4096 - 40) / 5) + windowBytes ≤ 2^32 ∧
      62 * (arenaEnd ((windowBytes - 4096 - 40) / 5) + windowBytes) + 2^32 + windowBytes +
        rounding devBound ≤ 62 * 2^32 + devBound := by decide +kernel
  have size : imageEnd + 2 * windowBytes + 1 ≤ 2^32 := by decide +kernel
  have spec := threshold_spec (base := devBound) (a := arenaEnd n) size
  have safe : imageEnd + windowBytes + 1 ≤ first := spec.1
  have layout : ∀ s ∈ image.segments, devBound + windowBytes ≤ s.pa ∧ s.pa + s.memsz ≤ imageEnd :=
    by decide +kernel
  refine ⟨pos,by decide,by decide +kernel,by decide +kernel,?_,?_,?_,?_,
    Nat.le_trans (Nat.add_le_add_right mono _) cap.1,spec.2,?_⟩
  · exact Nat.lt_of_lt_of_le (by decide +kernel) safe
  · intro s mem
    exact ⟨(layout s mem).1,Nat.le_trans (layout s mem).2 (Nat.le_trans (by decide +kernel) safe)⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans (by decide +kernel) safe,by decide +kernel⟩
  · exact Nat.le_of_lt safe
  · apply Nat.le_trans _ cap.2
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right mono _)) _) _) _

/-- The lower bound depends only on the enabled count. The placement
test for the DTB and the instruction traces are separate from these
machine and firmware conditions. -/
def Usable (m : MachineConfig) (r : Resources) (fw hid : Nat) : Prop :=
  r.ram.Within m.ram ∧ r.ram.base % 4096 = 0 ∧ r.ram.size % 4096 = 0 ∧
  r.ram.base < imageStart ∧ Reset.pc.toNat + Reset.size ≤ r.ram.base + fw ∧
  r.ram.base + fw ≤ imageStart ∧ bootBytes r.ids.length ≤ r.ram.size ∧
  r.ids.Nodup ∧ (∀ id ∈ r.ids, id < m.harts) ∧ hid ∈ r.ids

variable {m : MachineConfig} {r : Resources} {fw hid : Nat} {src : File}

instance : Decidable (Usable m r fw hid) := by
  unfold Usable RamBank.Within
  infer_instance

/-- No slot table is needed when the input comes from the decoder. -/
def CountFits (src : File) (r : Resources) : Prop :=
  40 + 5 * r.ids.length ≤ src.size

theorem CountFits.decoded (read : Runtime.discover src = some r) : CountFits src r := by
  have bound := discover_bytes read
  unfold CountFits
  omega

theorem CountFits.table {t : CpuTable src} (u : Uniform image src) (ok : t.Valid)
    (count : r.ids.length ≤ t.rows.length) : CountFits src r := by
  have bound := t.slot_bytes u ok
  unfold CountFits
  omega

section
variable [platform : Board]

private theorem Usable.range (u : Usable machine r fw hid)
    (slots : 40 + 5 * r.ids.length + 4096 ≤ windowBytes) :
    RamRange image r.ram.base (bootBytes r.ids.length) r.ids.length fw windowBytes := by
  have lower := Nat.le_trans platform.compatible.aboveDevices u.1.1
  obtain ⟨_,page,_,before,reset,upper,_,_,_,active⟩ := u
  exact (linked_range (List.length_pos_of_mem active) slots).moveBase
    lower page before reset (Nat.le_trans upper (by decide +kernel))

/-- Derive placement and allocation from the common byte bound. -/
theorem Usable.fits (u : Usable machine r fw hid) (count : CountFits src r)
    (len : src.size + 4096 ≤ windowBytes) :
    r.Fits machine image src (windowStart r.ram windowBytes) fw hid := by
  unfold CountFits at count
  have budget := u.range (by omega)
  obtain ⟨within,_,size,_,_,_,enough,distinct,present,on⟩ := u
  exact Resources.Fits.at_start budget enough size within (by omega) (by decide) len
    (Nat.le_refl _) distinct present on

theorem Usable.at_address (u : Usable machine r fw hid) (count : CountFits src r)
    (len : src.size + 4096 ≤ windowBytes) {pa : PAddr}
    (place : InWindow r.ram src.size windowBytes pa) :
    r.Fits machine image src pa fw hid := by
  unfold CountFits at count
  have budget := u.range (by omega)
  obtain ⟨within,_,size,_,_,_,enough,distinct,present,on⟩ := u
  exact Resources.Fits.of_range budget enough size within (by omega) place
    (Nat.le_refl _) distinct present on

/-- Use a low DTB for the PC-relative firmware instruction, even when
the bank crosses 4 GiB. The physical hart must fit the signed ADDI. -/
def firmwareFor (ram : RamBank) (hid : Nat) : Reset.Args :=
  Reset.forBoot hid (lowWindow ram windowBytes)

theorem Usable.reset (u : Usable machine r fw hid) (count : CountFits src r)
    (len : src.size + 4096 ≤ windowBytes) (small : hid < 2^11) :
    let a := firmwareFor r.ram hid
    r.Fits machine image src a.blob fw a.hid.toNat := by
  unfold CountFits at count
  have budget := u.range (by omega)
  obtain ⟨loc,lo,hi⟩ := budget.lowAddress u.2.2.2.2.2.2.1 u.2.2.1 (by decide) len
  dsimp only [firmwareFor]
  rw [Reset.forBoot_hid _ small,Reset.forBoot_blob _ lo hi loc.1]
  exact u.at_address count len loc

end

theorem bootBytes_mono {n k : Nat} (le : n ≤ k) : bootBytes n ≤ bootBytes k := by
  have bound : arenaEnd n ≤ arenaEnd k := Nat.add_le_add_left (apBytes_mono le) _
  dsimp only [bootBytes,threshold,RegionLayout.pageBytes]
  omega

/-- Check the slot list and enough space for every slot once. Every
enabled subset containing the selected slot can then boot. -/
theorem Usable.of_mask {hw : Hardware} {n i : Nat}
    (all : Usable m ⟨hw.ram,hw.ids n⟩ fw (hw.hartId i).toNat)
    (slot : i < n) (on : hw.enabled i = true) :
    Usable m (hw.resources n) fw (hw.hartId i).toNat := by
  obtain ⟨within,base,size,before,reset,upper,enough,distinct,present,_⟩ := all
  have sub := hw.enabled_sublist n
  exact ⟨within,base,size,before,reset,upper,Nat.le_trans (bootBytes_mono sub.length_le) enough,
    sub.nodup distinct,(fun id mem => present id (sub.subset mem)),hw.selected slot on⟩

/-- In the common numbered layout, slot i carries ID i. Slot count
and the set of enabled slots are independent inputs to this proof. -/
def numbered (ram : RamBank) (clock : BitVec 32) (enabled : Nat → Bool) : Hardware :=
  ⟨ram,clock,BitVec.ofNat 32,enabled⟩

def activeSlots (slots : Nat) (enabled : Nat → Bool) := (List.range slots).filter enabled

theorem numbered_resources (ram : RamBank) (clock : BitVec 32) (enabled : Nat → Bool)
    {slots : Nat} (bound : slots ≤ 2^32) :
    (numbered ram clock enabled).resources slots = ⟨ram,activeSlots slots enabled⟩ := by
  unfold Hardware.resources numbered
  congr 1
  refine List.map_congr_left (g := id) ?_ |>.trans (List.map_id _)
  intro i mem
  have smaller := List.mem_range.mp (List.mem_filter.mp mem).1
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le smaller bound)

variable [platform : Board]

theorem usable_numbered (ram : RamBank) (clock : BitVec 32) (enabled : Nat → Bool)
    {slots i : Nat} (bound : slots ≤ 2^32)
    (bank : ram.Within machine.ram) (basePage : ram.base % 4096 = 0)
    (sizePage : ram.size % 4096 = 0) (low : ram.base < imageStart)
    (enough : bootBytes (activeSlots slots enabled).length ≤ ram.size)
    (present : ∀ id < slots, enabled id = true → id < machine.harts)
    (selected : i < slots) (on : enabled i = true) :
    Usable machine ((numbered ram clock enabled).resources slots) (imageStart - ram.base) i := by
  rw [numbered_resources _ _ _ bound]
  have floor : ram.base + (imageStart - ram.base) = imageStart := Nat.add_sub_of_le (Nat.le_of_lt low)
  have reset : Reset.pc.toNat + Reset.size ≤ imageStart := by decide +kernel
  refine ⟨bank,basePage,sizePage,low,?_,?_,enough,List.filter_sublist.nodup List.nodup_range,?_,
    List.mem_filter.mpr ⟨List.mem_range.mpr selected,on⟩⟩
  · exact Nat.le_trans reset (Nat.le_of_eq floor.symm)
  · exact Nat.le_of_eq floor
  intro id h
  obtain ⟨slot,active⟩ := List.mem_filter.mp h
  exact present id (List.mem_range.mp slot) active

variable [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- For any verified source tree, use its own number of slots and a
clock and enabled mask chosen at launch. This theorem has no argument
for the trace, the loaded ELF segments or allocation geometry of the
configured tree. They are derived for the actual linked program. -/
theorem numbered_boot (t : CpuTable src) (u : Uniform image src) (ok : t.Valid)
    (payloads : Payloads.protects src = true) (len : src.size + 4096 ≤ windowBytes)
    (ram : RamBank) (clock : BitVec 32) (enabled : Nat → Bool) (i : Nat)
    (bank : ram.Within machine.ram) (basePage : ram.base % 4096 = 0)
    (sizePage : ram.size % 4096 = 0) (low : ram.base < imageStart)
    (short : (Fdt.memoryWidths src).size = .one → ram.size < 2^32)
    (enough : bootBytes (activeSlots t.rows.length enabled).length ≤ ram.size)
    (present : ∀ id < t.rows.length, enabled id = true → id < machine.harts)
    (selected : i < t.rows.length) (on : enabled i = true) (xs : List (Payloads.Update src) := []) :
    SupervisorSafety (GF := GF) image (t.patched (numbered ram clock enabled) xs)
      (windowStart ram windowBytes) (imageStart - ram.base) i := by
  have fields := t.slot_bytes u ok
  have limit : t.rows.length ≤ 2^32 := by unfold windowBytes at len; omega
  have usable := usable_numbered ram clock enabled limit bank basePage sizePage low enough
    present selected on
  exact t.supervisor _ code.onBoard u ok payloads short
    (usable.fits (.table u ok (t.count_le _)) len) xs

theorem numbered_reset (t : CpuTable src) (u : Uniform image src) (ok : t.Valid)
    (payloads : Payloads.protects src = true) (len : src.size + 4096 ≤ windowBytes)
    (ram : RamBank) (clock : BitVec 32) (enabled : Nat → Bool) (i : Nat)
    (bank : ram.Within machine.ram) (basePage : ram.base % 4096 = 0)
    (sizePage : ram.size % 4096 = 0) (low : ram.base < imageStart)
    (short : (Fdt.memoryWidths src).size = .one → ram.size < 2^32)
    (enough : bootBytes (activeSlots t.rows.length enabled).length ≤ ram.size)
    (present : ∀ id < t.rows.length, enabled id = true → id < machine.harts)
    (selected : i < t.rows.length) (on : enabled i = true) (small : i < 2^11)
    (xs : List (Payloads.Update src) := []) :
    ResetSafety (GF := GF) image (t.patched (numbered ram clock enabled) xs)
      (imageStart - ram.base) (firmwareFor ram i) := by
  have fields := t.slot_bytes u ok
  have limit : t.rows.length ≤ 2^32 := by unfold windowBytes at len; omega
  have usable := usable_numbered ram clock enabled limit bank basePage sizePage low enough
    present selected on
  exact t.reset _ code.onBoard u ok payloads short
    (usable.reset (.table u ok (t.count_le _)) len small) xs

end M0.FileChecks
