import M0.Runtime.Metadata.Borrow.Slot.Link
import M0.Runtime.Metadata.Fill.StoreAt

/-! Subword accesses to any descriptor field. Derive translations from
the dynamically built page tables, even for stores within a doubleword. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL LeanRV64D M0.Mapped Allocation Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {b : BootConfig} {a : PAddr} {i n j : Nat}

theorem fieldNat {q : PAddr} (h : q.toNat % 8 = 0) (hi : i < 8) :
    (q + BitVec.ofNat 64 i).toNat = q.toNat + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem fieldAligned {q : PAddr} (h : q.toNat % 8 = 0) (hi : i < 8)
    (size : 8 % n = 0) (low : i % n = 0) : (q + BitVec.ofNat 64 i).toNat % n = 0 := by
  rw [fieldNat h hi,Nat.add_mod,low,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero size)
    (Nat.dvd_of_mod_eq_zero h))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem translateField (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Frame b a) (hj : j < 8) (hi : i < 8)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (allow : KPerm.rw.allows acc = true) :
    transSpecA cpu cfg (Tree.token (GF := GF) cpu b rsw)
      (va a j + BitVec.ofNat 64 i) acc (pa b a j + BitVec.ofNat 64 i) := by
  have inside : offset b a j + i < 4096 := by unfold offset; omega
  rw [h.va_eq p cov j,h.cell_eq p j hj,BitVec.add_assoc,BitVec.add_assoc,
    ← BitVec.ofNat_add]
  exact Tree.translate cpu hc rsw p cov ram (h.pageBound p) inside acc hacc allow

theorem field (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Frame b a) (hj : j < 8) (hi : i < 8) (bound : i+n ≤ 8)
    (size : 8 % n = 0) (low : i % n = 0) :
    Fill.Writable cpu cfg (Tree.token (GF := GF) cpu b rsw)
      (va a j + BitVec.ofNat 64 i) (pa b a j + BitVec.ofNat 64 i) n := by
  refine ⟨fieldAligned (h.vaAligned j) hi size low,?_,
    fieldAligned (h.paAligned p j hj) hi size low,
    translateField cpu hc p cov ram h hj hi _ (Or.inr (Or.inr (Or.inl rfl))) rfl⟩
  obtain ⟨lower,upper⟩ := h.inRam p ram j hj
  rw [inRam,fieldNat (h.paAligned p j hj) hi]
  omega

end M0.Runtime.Metadata.Borrow.Slot
