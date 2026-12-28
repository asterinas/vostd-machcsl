import M0.Safety.Capacity

/-! Check a lower bound on RAM once, independently of the advertised
bank size. Firmware may put the device tree anywhere in a window near
the end of low RAM or higher in the boot mapping. The bank itself can extend beyond it.
The sufficient conditions below do not replace the exact placement
test for other firmware layouts. -/
namespace M0.Runtime
open MachCSL M0.Regions.Normalize Geometry DtbPlacement

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

/-- The budget allows the tracked base to be rounded down by part of a
256 KiB group and the last descriptor allocation to take a whole page. -/
def rounding (base : Nat) := base % 0x40000 + 0x3ffff

private theorem descriptor_bound {b : BootConfig} (v : b.Valid) :
    64 * FrameMeta.bytesFor b.ram + b.ram.base ≤ b.ram.limit + rounding b.ram.base := by
  rw [FrameMeta.bytesFor,Geometry.pageCount v]
  unfold RamBank.limit rounding
  omega

/-- The two high spans lie on opposite sides of the DTB. If neither
fits the array, the bank ends within two array lengths and one window
of 4 GiB. Combining that fact with the 1/64 descriptor ratio gives
the coefficient 62 in the low-pool check. -/
private theorem span_bound {top base a gap pad q pages bytes : Nat}
    (charge : 64 * bytes + base ≤ top + pad)
    (start : 64 * (a + gap) + pad ≤ 63 * top + base)
    (low : 62 * (a + gap) + 2^32 + gap + pad ≤ 62 * 2^32 + base)
    (limit : a + gap ≤ 2^32)
    (address : min top (2^32) ≤ q + gap) (blob : pages ≤ gap) :
    a ≤ min q (2^32) ∧ (a + bytes ≤ min q (2^32) ∨
      bytes ≤ max (q - 2^32) (top - max (q + pages) (2^32))) := by
  have fits : a + gap + bytes ≤ top := by omega
  have arena : a ≤ min q (2^32) := by omega
  refine ⟨arena,?_⟩
  by_cases high : bytes ≤ max (q - 2^32) (top - max (q + pages) (2^32))
  · exact Or.inr high
  left
  have close : top < 2^32 + gap + 2 * bytes := by
    clear charge start low limit address fits arena
    have lt := Nat.lt_of_not_ge high
    rw [Nat.max_lt] at lt
    obtain ⟨one,two⟩ := lt
    clear high
    omega
  clear high
  have enough : a + gap + bytes ≤ 2^32 := by omega
  clear start charge low close
  omega

/-- One check for this ELF, RAM base, CPU count, firmware reservation,
minimum bank size and maximum distance below the mapped ceiling. -/
def RamRange (img : Image) (base minimum n fw gap : Nat) : Prop :=
  let top := base + minimum
  let first := min top (2^32) - gap
  0 < n ∧ base % 4096 = 0 ∧ base < imageStart ∧
  Reset.pc.toNat + Reset.size ≤ base + fw ∧ base + fw < first ∧
  (∀ s ∈ img.segments, base + fw ≤ s.pa ∧ s.pa + s.memsz ≤ first) ∧
  imageEnd + (imageStart - base) + 1 ≤ min first (2^32) ∧
  imageEnd + gap ≤ first ∧ arenaEnd n + gap ≤ 2^32 ∧
  64 * (arenaEnd n + gap) + rounding base ≤ 63 * top + base ∧
  62 * (arenaEnd n + gap) + 2^32 + gap + rounding base ≤ 62 * 2^32 + base

/-- Addresses inside the window must be page aligned. After the blob
leave one page in RAM, including when the boot map ends below RAM. -/
def InWindow (ram : RamBank) (bytes gap : Nat) (pa : PAddr) : Prop :=
  pa.toNat % 4096 = 0 ∧ min ram.limit (2^32) ≤ pa.toNat + gap ∧
  pa.toNat + bytes ≤ 2^39 ∧ pa.toNat + bytes + 4096 ≤ ram.limit ∧ bytes + 4096 ≤ gap

variable {m : MachineConfig} {img : Image} {ram : RamBank} {pa : PAddr}
    {base minimum n k fw gap bytes : Nat}

instance : Decidable (RamRange img base minimum n fw gap) := by
  unfold RamRange
  infer_instance

instance : Decidable (InWindow ram bytes gap pa) := by
  unfold InWindow
  infer_instance

theorem RamRange.shrink (ok : RamRange img base minimum n fw gap)
    (pos : 0 < k) (le : k ≤ n) : RamRange img base minimum k fw gap := by
  obtain ⟨_,page,lo,reset,floor,elf,first,tail,limit,start,low⟩ := ok
  have mono : arenaEnd k ≤ arenaEnd n := Nat.add_le_add_left (apBytes_mono le) _
  exact ⟨pos,page,lo,reset,floor,elf,first,tail,by omega,by omega,by omega⟩

/-- Moving the visible base upward loses the leading partial frame
group at most once per boundary. Keeping the same minimum *size* and
not increasing the firmware ceiling preserves all the bounds. -/
theorem RamRange.moveBase {newBase newFw : Nat}
    (ok : RamRange img base minimum n fw gap)
    (le : base ≤ newBase) (page : newBase % 4096 = 0)
    (before : newBase < imageStart)
    (reset : Reset.pc.toNat + Reset.size ≤ newBase + newFw)
    (ceiling : newBase + newFw ≤ base + fw) :
    RamRange img newBase minimum n newFw gap := by
  obtain ⟨pos,_,_,_,floor,elf,first,tail,limit,start,low⟩ := ok
  have drift : rounding newBase + base ≤ rounding base + newBase := by
    unfold rounding
    omega
  have higher : min (base + minimum) (2^32) - gap ≤ min (newBase + minimum) (2^32) - gap := by
    omega
  refine ⟨pos,page,before,reset,Nat.lt_of_le_of_lt ceiling (Nat.lt_of_lt_of_le floor higher),
    ?_,?_,Nat.le_trans tail higher,limit,?_,?_⟩
  · intro s mem
    exact ⟨Nat.le_trans ceiling (elf s mem).1,Nat.le_trans (elf s mem).2 higher⟩
  · omega
  · omega
  · omega

private theorem window_room {b : BootConfig}
    (valid : b.Valid)
    (limit : arenaEnd b.harts + gap ≤ 2^32)
    (start : 64 * (arenaEnd b.harts + gap) + rounding b.ram.base ≤ 63 * b.ram.limit + b.ram.base)
    (low : 62 * (arenaEnd b.harts + gap) + 2^32 + gap + rounding b.ram.base ≤ 62 * 2^32 + b.ram.base)
    (address : min b.ram.limit (2^32) ≤ b.dtbStart + gap)
    (blob : RegionLayout.pageBytes b.dtbBytes ≤ gap) : room b := by
  have arena : metaStart b = arenaEnd b.harts := by
    rw [arenaEnd,apBytes_eq,metaStart,copyStart,copiesStart,← Nat.add_assoc imageEnd]
    rfl
  rw [room,lowRoom,highRoom,arena]
  exact span_bound (descriptor_bound valid) start low limit address blob

private theorem window_selection {b : BootConfig}
    (valid : b.Valid) (lo : b.ram.base < imageStart)
    (first : imageEnd + (imageStart - b.ram.base) + 1 ≤ min b.dtbStart (2^32))
    (tail : imageEnd + gap ≤ b.dtbStart)
    (address : min b.ram.limit (2^32) ≤ b.dtbStart + gap) :
    forSelection b ≤ b.ram.size := by
  rw [selection_iff valid lo,selectionStart,Nat.max_le]
  exact ⟨first,by omega⟩

private theorem aligned_top (basePage : ram.base % 4096 = 0)
    (sizePage : ram.size % 4096 = 0) : ram.limit % 4096 = 0 := by
  unfold RamBank.limit
  omega

theorem InWindow.rounded (loc : InWindow ram bytes gap pa) : RegionLayout.pageBytes bytes ≤ gap := by
  have := loc.2.2.2.2
  unfold RegionLayout.pageBytes
  omega

/-- Choose a page near the top of either the full linear map (2^39)
or the 32-bit address range reachable from the reset stub (2^32).
The RAM itself can extend beyond either ceiling. -/
def windowAt (ram : RamBank) (gap ceiling : Nat) : PAddr :=
  BitVec.ofNat 64 (min ram.limit ceiling - gap)

abbrev windowStart (ram : RamBank) (gap : Nat) := windowAt ram gap (2^39)
abbrev lowWindow (ram : RamBank) (gap : Nat) := windowAt ram gap (2^32)

theorem windowAt_mem {ceiling : Nat} (endPage : ram.limit % 4096 = 0)
    (low : 2^32 ≤ ceiling) (high : ceiling ≤ 2^39) (cap : ceiling % 4096 = 0)
    (small : gap ≤ min ram.limit ceiling) (page : gap % 4096 = 0)
    (fits : bytes + 4096 ≤ gap) : InWindow ram bytes gap (windowAt ram gap ceiling) := by
  unfold InWindow windowAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : min ram.limit ceiling - gap < 2^64)]
  omega

/-- Only the machine bounds, bank alignment and DTB placement remain
to be checked when the RAM size varies. -/
theorem RamRange.capacity (ok : RamRange img ram.base minimum n fw gap)
    (enough : minimum ≤ ram.size) (size : ram.size % 4096 = 0)
    (top : ram.limit < 2^64) (within : ram.Within m.ram) (harts : n ≤ m.harts)
    (header : 40 ≤ bytes) (loc : InWindow ram bytes gap pa) :
    LaunchCapacity m img bytes ram n pa fw := by
  obtain ⟨pos,page,lo,reset,floor,elf,first,tail,limit,start,low⟩ := ok
  have endPage := aligned_top page size
  have rounded := loc.rounded
  obtain ⟨aligned,addr,mapped,high,_⟩ := loc
  have bigger : ram.base + minimum ≤ ram.limit := Nat.add_le_add_left enough _
  have begin : min (ram.base + minimum) (2^32) - gap ≤ pa.toNat := by omega
  have above := Nat.lt_of_lt_of_le floor begin
  let b : BootConfig := ⟨ram,n,fw,ram.limit-pa.toNat,bytes⟩
  have valid : b.Valid := by
    refine ⟨pos,page,size,top,?_,?_,header,?_⟩
    · change fw + (ram.limit - pa.toNat) < ram.size
      unfold RamBank.limit at high ⊢
      omega
    · change (ram.limit - pa.toNat) % 4096 = 0
      omega
    · change bytes ≤ ram.limit - pa.toNat
      omega
  have atPa : b.dtbStart = pa.toNat := by
    change ram.limit - (ram.limit - pa.toNat) = _
    omega
  refine ⟨by omega,⟨valid,harts,within⟩,?_,reset,lo,?_,?_⟩
  · change img.fits b = true
    refine List.all_eq_true.mpr fun s mem => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (elf s mem).1,decide_eq_true ?_⟩
    rw [valid.dtb_toNat,atPa]
    exact Nat.le_trans (elf s mem).2 begin
  · change bytes + 4096 ≤ ram.limit - pa.toNat
    omega
  · change Geometry.minimum b ≤ b.ram.size
    rw [minimum_iff,← room_iff valid lo]
    have here : min b.ram.limit (2^32) ≤ b.dtbStart + gap := by rw [atPa]; exact addr
    refine ⟨window_room valid limit (Nat.le_trans start ?_) low here rounded,
      window_selection valid lo ?_ ?_ here,?_⟩
    · change 63 * (ram.base + minimum) + ram.base ≤ 63 * ram.limit + ram.base
      omega
    · rw [atPa]
      exact Nat.le_trans first (by omega)
    · rw [atPa]
      exact Nat.le_trans tail begin
    · rw [atPa]
      exact mapped

/-- With the default choice of address, the only size test on a new
file is whether the padded end and the trailing page fit the window. -/
theorem RamRange.atStart (ok : RamRange img ram.base minimum n fw gap)
    (enough : minimum ≤ ram.size) (size : ram.size % 4096 = 0)
    (top : ram.limit < 2^64) (within : ram.Within m.ram) (harts : n ≤ m.harts)
    (header : 40 ≤ bytes) (page : gap % 4096 = 0) (fits : bytes + 4096 ≤ gap) :
    LaunchCapacity m img bytes ram n (windowStart ram gap) fw := by
  apply ok.capacity enough size top within harts header
  have bound := ok.2.2.2.2.1
  have bigger : ram.base + minimum ≤ ram.limit := Nat.add_le_add_left enough _
  exact windowAt_mem (aligned_top ok.2.1 size) (by decide) (by decide) (by decide)
    (by omega) page fits

/-- The low address also lies in the positive AUIPC reach of the
reset firmware. This proof does not bound the bank by that reach. -/
theorem RamRange.lowAddress (ok : RamRange img ram.base minimum n fw gap)
    (enough : minimum ≤ ram.size) (size : ram.size % 4096 = 0)
    (page : gap % 4096 = 0) (fits : bytes + 4096 ≤ gap) :
    let pa := lowWindow ram gap
    InWindow ram bytes gap pa ∧ Reset.pc.toNat ≤ pa.toNat ∧ pa.toNat < 2^32 := by
  obtain ⟨_,basePage,_,reset,floor,_⟩ := ok
  have bigger : ram.base + minimum ≤ ram.limit := Nat.add_le_add_left enough _
  refine ⟨windowAt_mem (aligned_top basePage size) (by decide) (by decide) (by decide)
    (by omega) page fits,?_⟩
  dsimp only [lowWindow,windowAt]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : min ram.limit (2^32) - gap < 2^64)]
  omega

end M0.Runtime
