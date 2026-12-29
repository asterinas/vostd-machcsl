import M0.Code.Elf
import MachCSL.Binary.Text
import MachCSL.Binary.Symbols

/-! Linker addresses for a kernel that starts in Bare mode and constructs
one high 2 MiB boot leaf. Stack and page table symbols are physical.
The remaining post-switch addresses are virtual. -/

namespace M0
open MachCSL
open MachCSL.Binary (Addr)

structure KernelLayout where
  entry : Addr
  kernelBase : Addr
  physBase : Addr
  rootPageTable : Addr
  bootL3 : Addr
  fallbackL3 : Addr
  bootL2 : Addr
  stackBottom : Addr
  stackTop : Addr
  high : Addr
  bssLoop : Addr
  bssExit : Addr
  bssStart : Addr
  bssEnd : Addr
  loadedOffset : Addr
  cpuLocal : Addr
  riscvBoot : Addr
  memcpy : Addr
  memcpyImpl : Addr
  parseRegions : Addr
  deviceTree : Addr
  earlyInfo : Addr

namespace KernelLayout

def offset (l : KernelLayout) := l.kernelBase - l.physBase
def phys (l : KernelLayout) (va : Addr) := va - l.offset
def highStack (l : KernelLayout) := l.stackTop + l.offset
def bssSize (l : KernelLayout) := l.bssEnd.toNat - l.bssStart.toNat
def tablePPN (l : KernelLayout) := l.rootPageTable >>> 12

/-- The FDT and early boot records contain doublewords, followed by a
Once word and padding. Their relative order is chosen by the linker. -/
abbrev globalSlots (lo hi tree info : Nat) : Prop :=
  tree % 8 = 0 ∧ info % 8 = 0 ∧
  lo ≤ tree ∧ tree + 64 ≤ hi ∧ lo ≤ info ∧ info + 0x3078 ≤ hi ∧
  (tree + 64 ≤ info ∨ info + 0x3078 ≤ tree)

/-- Natural-number bounds rule out address wraparound. The ordering is
the boot linker convention. It also separates the page tables, stack,
text and zero-fill region. -/
structure Valid (l : KernelLayout) (bank : RamBank := bootConfig.ram) : Prop where
  base : l.physBase.toNat % 0x200000 = 0
  ram : bank.contains l.physBase 0x200000
  highMap : l.kernelBase.toNat = 0xffffffff00000000 + l.physBase.toNat
  limit : l.kernelBase.toNat + 0x200000 ≤ 2^64
  start : l.entry = l.physBase
  tables : l.entry.toNat + 4096 ≤ l.rootPageTable.toNat ∧
    l.rootPageTable.toNat + 4096 ≤ l.bootL3.toNat ∧
    l.bootL3.toNat + 4096 ≤ l.fallbackL3.toNat ∧
    l.fallbackL3.toNat + 4096 ≤ l.bootL2.toNat ∧
    l.bootL2.toNat + 4096 ≤ l.stackBottom.toNat
  pages : l.rootPageTable.toNat % 4096 = 0 ∧ l.bootL3.toNat % 4096 = 0 ∧
    l.fallbackL3.toNat % 4096 = 0 ∧ l.bootL2.toNat % 4096 = 0
  stack : l.stackBottom.toNat < l.stackTop.toNat ∧ l.stackTop.toNat % 16 = 0 ∧
    l.stackTop.toNat + 0xffffffff00000000 ≤ l.high.toNat
  text : l.high.toNat ≤ l.bssLoop.toNat ∧ l.bssLoop.toNat + 12 = l.bssExit.toNat ∧
    l.bssExit.toNat + 18 ≤ l.cpuLocal.toNat
  aligned : l.high.toNat % 2 = 0 ∧ l.bssLoop.toNat % 2 = 0 ∧ l.bssStart.toNat % 8 = 0
  offsetSlot : l.loadedOffset.toNat % 8 = 0 ∧ l.bssExit.toNat + 18 ≤ l.loadedOffset.toNat ∧
    l.loadedOffset.toNat + 8 ≤ l.cpuLocal.toNat
  data : l.cpuLocal.toNat ≤ l.bssStart.toNat ∧ l.bssStart.toNat ≤ l.bssEnd.toNat ∧
    l.bssEnd.toNat ≤ l.kernelBase.toNat + 0x200000
  globals : globalSlots l.bssStart.toNat l.bssEnd.toNat l.deviceTree.toNat l.earlyInfo.toNat
  functions : [l.riscvBoot, l.memcpy, l.memcpyImpl, l.parseRegions].all (fun a =>
    a.toNat % 2 == 0 && l.stackTop.toNat + 0xffffffff00000000 ≤ a.toNat &&
    a.toNat + 4 ≤ l.cpuLocal.toNat) = true

theorem Valid.offset_eq {l : KernelLayout} {bank : RamBank} (h : l.Valid bank) : l.offset = 0xffffffff00000000 := by
  apply BitVec.eq_of_toNat_eq
  have he := h.highMap
  simp [offset]
  omega

theorem Valid.bss_extent {l : KernelLayout} {bank : RamBank} (h : l.Valid bank) :
    l.bssStart.toNat + l.bssSize = l.bssEnd.toNat := by
  have hd := h.data
  unfold bssSize
  omega

/-- Translation preserves containment, separation and alignment of the
two records. The physical end is expressed as in the BSS clear loop. -/
theorem Valid.physicalSlots {l : KernelLayout} {bank : RamBank} (h : l.Valid bank) :
    globalSlots (l.phys l.bssStart).toNat ((l.phys l.bssStart).toNat + l.bssSize)
      (l.phys l.deviceTree).toNat (l.phys l.earlyInfo).toNat := by
  have hs := h.stack
  have ht := h.text
  have hd := h.data
  have hg := h.globals
  have he := h.bss_extent
  unfold globalSlots at hg ⊢
  have pa (a : Addr) (ha : l.bssStart.toNat ≤ a.toNat) :
      (l.phys a).toNat = a.toNat - 0xffffffff00000000 := by
    rw [phys, h.offset_eq, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    rfl
  rw [pa l.bssStart (Nat.le_refl _), pa l.deviceTree (by omega), pa l.earlyInfo (by omega)]
  omega

theorem Valid.bss_separate {l : KernelLayout} {bank : RamBank} (h : l.Valid bank) :
    l.stackTop.toNat ≤ (l.phys l.bssStart).toNat ∧
    (l.phys l.bssStart).toNat + l.bssSize ≤ l.physBase.toNat + 0x200000 := by
  have hs := h.stack
  have ht := h.text
  have hd := h.data
  have hb := h.highMap
  rw [phys, h.offset_eq]
  simp [bssSize]
  omega

/-- Verify the loaded segment geometry independently of the symbol names. -/
def matchesImage (l : KernelLayout) (img : Image) : Bool :=
  img.entry == l.entry.toNat &&
  img.segments.any (fun s => s.pa == l.physBase.toNat && s.va == s.pa &&
    l.stackTop.toNat ≤ s.pa + s.memsz) &&
  img.segments.any (fun s => s.flags &&& 2 == 2 && s.va + s.filesz ≤ l.bssStart.toNat &&
    l.bssEnd.toNat ≤ s.va + s.memsz && s.pa + (l.bssStart.toNat - s.va) == (l.phys l.bssStart).toNat) &&
  [l.high, l.bssLoop, l.bssExit, l.riscvBoot, l.memcpy, l.memcpyImpl, l.parseRegions].all
    (fun pc => img.physical? pc.toNat == some (l.phys pc).toNat)

theorem zero {l : KernelLayout} {img : Image} (h : l.matchesImage img = true)
    (p : Nat) (hl : (l.phys l.bssStart).toNat ≤ p)
    (hu : p < (l.phys l.bssStart).toNat + l.bssSize)
    (hd : ∀ s ∈ img.segments, ∀ t ∈ img.segments, s ≠ t → s.disjoint t = true) :
    img.boot.byte p = 0 := by
  simp only [matchesImage, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨s, hs, ⟨⟨_, hsl⟩, hsu⟩, hsa⟩ := h.1.2
  unfold bssSize at hu
  have hit : s.contains p = true := by simp [Binary.Segment.contains]; omega
  have found : (img.segments.find? fun t => t.contains p).isSome :=
    List.find?_isSome.mpr ⟨s, hs, hit⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp found
  have he : s = t := by
    apply Classical.byContradiction
    intro hne
    have hx := hd s hs t (List.mem_of_find?_eq_some ht) hne
    have hh := List.find?_some ht
    simp [Binary.Segment.disjoint, Binary.Segment.contains] at hx hh hit
    omega
  subst t
  apply img.zero_fill s p ht
  omega

end KernelLayout
end M0
