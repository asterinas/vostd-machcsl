import M0.DeviceTree.Parser

/-! Disjointness of the parser's input from the code, stack and globals
comes from the ELF placement check and the end of the linked BSS. -/

namespace M0.Runtime.Input
open MachCSL M0.Mapped

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private def Floor (a : PAddr) := Bss.startPA.toNat + Bss.size ≤ a.toNat

private def Above (r : FreeRAM) := ∀ a n, Floor a → r.allows a n = true

private theorem avoid {xs : List PAddr} {n : Nat}
    (h : xs.all (fun p => decide (p.toNat + n ≤ Bss.startPA.toNat + Bss.size)) = true)
    {a : PAddr} {m : Nat} (ha : Floor a) : avoids xs n a m = true := by
  simp only [avoids, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun p hp => Or.inl (Nat.le_trans (h p hp) ha)

private theorem Above.rows {r : FreeRAM} (hr : Above r) (xs : Switch.Code)
    (h : (pcs xs).all (fun p => decide (p.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true :=
      by decide +kernel) : Above (r.takeRows xs) := by
  intro a n ha
  exact (Bool.and_eq_true _ _).mpr ⟨hr a n ha, avoid h ha⟩

private theorem Above.slots {r : FreeRAM} (hr : Above r) (xs : Slots)
    (h : xs.all (fun q => decide (q.1.toNat + q.2 ≤ Bss.startPA.toNat + Bss.size)) = true :=
      by decide +kernel) : Above (r.takeSlots xs) := by
  intro a n ha
  refine (Bool.and_eq_true _ _).mpr ⟨hr a n ha, ?_⟩
  simp only [List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun q hq => Or.inl (Nat.le_trans (h q hq) ha)

private theorem bss : Above afterBss := by
  intro a n ha
  change bssAvailable a n = true
  simp only [bssAvailable, bootAvailable, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨avoid (by decide +kernel) ha, avoid (by decide +kernel) ha⟩, avoid (by decide +kernel) ha⟩,
    Or.inl ha⟩, Or.inl (Nat.le_trans (by decide +kernel) ha)⟩

private theorem kernel : Above kernelRAM := by
  intro a n ha
  change (bssAvailable a n && decide (apart 0 Bare.entryPC.toNat a n)) = true
  exact (Bool.and_eq_true _ _).mpr ⟨bss a n ha,
    decide_eq_true (Or.inl (Nat.le_trans (by decide +kernel) ha))⟩

structure ParserMemory (r : FreeRAM) : Prop where
  sbi : r.rowsOK Sbi.rows = true
  post : (r.takeRows Sbi.rows).rowsOK Rust.afterRows = true
  hart : ((r.takeRows Sbi.rows).takeRows Rust.afterRows).slotsOK Rust.afterSlots = true
  parser : r.takeSbi.rowsOK Rust.Fdt.rows = true
  slots : (r.takeSbi.takeRows Rust.Fdt.rows).slotsOK Rust.Fdt.initSlots = true
  free : ∀ (a : PAddr) (n : Nat), Bss.startPA.toNat + Bss.size ≤ a.toNat →
    r.takeSbi.takeParser.allows a n = true

private theorem aboveParser {r : FreeRAM} (hr : Above r) :
    Above (afterConsole r).takeSbi.takeParser :=
  ((((((hr.rows Rust.entryRows).slots Rust.entrySlots).rows Sbi.rows).rows Rust.afterRows).slots
    Rust.afterSlots).rows Rust.Fdt.rows).slots Rust.Fdt.initSlots

theorem handoffMemory : ParserMemory (afterConsole afterBss) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, aboveParser bss⟩ <;> decide +kernel

theorem kernelMemory : ParserMemory (afterConsole kernelRAM) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, aboveParser kernel⟩ <;> decide +kernel

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)

theorem afterBssEnd {img : Image} (hc : Parser img)
    (fits : img.fits i.config = true) : Bss.startPA.toNat + Bss.size ≤ pa.toNat := by
  have hb := hc.bssLayout
  simp only [Image.bssLayoutOK, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hb
  obtain ⟨s, hs, ⟨⟨_, start⟩, _⟩, size⟩ := hb.1.2
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, i.address] at fits
  rw [← start, ← size]
  exact (fits s hs).2

theorem headerFree {r : FreeRAM} (mem : ParserMemory r) {img : Image} (hc : Parser img)
    (fits : img.fits i.config = true) : r.takeSbi.takeParser.allows pa 40 = true :=
  mem.free _ _ (i.afterBssEnd hc fits)

end M0.Runtime.Input
