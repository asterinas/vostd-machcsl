import M0.Runtime.LinkedProgram
import M0.Runtime.TailReserve

/-! Check the linked instruction fetches against a small cover of physical
intervals. Each interval is disjoint from the old allocations. Inclusion
then justifies all smaller fetches without comparing every pair of PCs. -/

namespace M0.Runtime.ProgramLayout
open MachCSL M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private def Down (r : FreeRAM) : Prop :=
  ∀ ⦃a : PAddr⦄ ⦃n : Nat⦄ ⦃b : PAddr⦄ ⦃m : Nat⦄, a.toNat ≤ b.toNat →
    b.toNat + m ≤ a.toNat + n → r.allows a n = true → r.allows b m = true

private theorem apartDown {a b c : PAddr} {n m k : Nat}
    (lo : a.toNat ≤ b.toNat) (hi : b.toNat + m ≤ a.toNat + n) (ha : apart c k a n) :
    apart c k b m := by
  unfold apart at *
  omega

private theorem avoidsDown {xs : List PAddr} {a b : PAddr} {n m k : Nat}
    (lo : a.toNat ≤ b.toNat) (hi : b.toNat + m ≤ a.toNat + n)
    (ha : avoids xs k a n = true) : avoids xs k b m = true := by
  simp only [avoids, List.all_eq_true, decide_eq_true_eq] at ha ⊢
  exact fun c hc => apartDown lo hi (ha c hc)

private theorem Down.rows {r : FreeRAM} (d : Down r) (code : Switch.Code) :
    Down (r.takeRows code) := by
  intro a n b m lo hi h
  simp only [FreeRAM.takeRows, Bool.and_eq_true] at h ⊢
  exact ⟨d lo hi h.1, avoidsDown lo hi h.2⟩

private theorem Down.slots {r : FreeRAM} (d : Down r) (xs : Slots) :
    Down (r.takeSlots xs) := by
  intro a n b m lo hi h
  simp only [FreeRAM.takeSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨d lo hi h.1, fun c hc => apartDown lo hi (h.2 c hc)⟩

private theorem Down.range {r : FreeRAM} (d : Down r) (c : PAddr) (k : Nat) :
    Down (r.takeRange c k) := by
  intro a n b m lo hi h
  simp only [FreeRAM.takeRange, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨d lo hi h.1, apartDown lo hi h.2⟩

private theorem initial : Down afterBss := by
  intro a n b m lo hi h
  simp only [afterBss, bssAvailable, bootAvailable, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨hf, hw⟩, hrows⟩, hb⟩, hr⟩ := h
  exact ⟨⟨⟨⟨avoidsDown lo hi hf, avoidsDown lo hi hw⟩, avoidsDown lo hi hrows⟩,
    apartDown lo hi hb⟩, apartDown lo hi hr⟩

private theorem closed : Down Input.tailStatic := by
  have r₁ : Down Input.parserRAM := ((initial.range _ _).rows _).slots _
  have r₂ : Down Input.parserRAM.takeSbi := ((r₁.rows _).rows _).slots _
  have r₃ : Down Input.parserRAM.takeSbi.takeParser := (r₂.rows _).slots _
  have r₄ : Down Input.parserRAM.takeSbi.takeParser.takePostFdt := (r₃.rows _).slots _
  have r₅ : Down (Input.afterFind Input.parserRAM.takeSbi.takeParser) :=
    (((r₄.rows _).range _ _).range _ _).rows _
  exact (r₅.range _ _).range _ _

private def interval (lo hi : PAddr) : PAddr × Nat := (phys lo, hi.toNat - lo.toNat)

/-- Maximal groups of new fetches separated by previously claimed windows.
The second interval stops exactly where the shared bytes at infoSlow begin. -/
private def spans : Slots :=
  [interval KA.ostdInit (KA.normalizeRegions + 0x3b6),
   interval (KA.infoOnce + 0x26) KA.infoSlow,
   interval (KA.infoSlow + 0xd0) (Blocks.apOnceStart + 0x84),
   interval KA.fdtChild (KA.processorCount + 0x234),
   interval (KA.riscv_boot + 0x182) (KA.cpus + 0x128),
   interval (KA.chosen + 0x3c) (KA.fdtMemory + 0x48),
   interval KA.findNode (KA.memcpy + 0x8)]

private theorem reserved : spans.all (fun s => Input.tailStatic.allows s.1 s.2) = true := by
  decide +kernel

private def width (pc : PAddr) := if pc == phys KA.infoSlow - 2 then 2 else 4

private theorem partition : (pcs program.rows).all (fun pc =>
    spans.any (fun s => decide (s.1.toNat ≤ pc.toNat ∧
      pc.toNat + width pc ≤ s.1.toNat + s.2))) = true := by
  decide +kernel

theorem below : (pcs program.rows).all (fun a =>
    decide (a.toNat + 4 ≤ Bss.startPA.toNat + Bss.size)) = true := by decide +kernel

theorem covered : (pcs program.rows).all (fun a =>
    decide (kernelWindow.contains a 4)) = true := by decide +kernel

theorem available : Input.fresh program.rows = true := by
  apply List.all_eq_true.mpr
  intro pc hp
  obtain ⟨s, hs, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp partition pc hp)
  obtain ⟨lo, hi⟩ := of_decide_eq_true h
  have ok := closed lo hi (List.all_eq_true.mp reserved s hs)
  unfold width at ok
  split <;> rename_i hpc <;> simpa only [hpc, ite_true, ite_false, Bool.false_eq_true] using ok

end M0.Runtime.ProgramLayout
