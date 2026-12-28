import MachCSL.Configured

/-! Bounds connecting a board to the reset registers and the MMIO fabric. -/
namespace MachCSL
open Sail LeanRV64D LeanRV64D.Functions

private theorem matched_range (rs : List PMA_Region) (base size : BitVec 64) (r : PMA_Region)
    (h : matching_pma_region_bits_range rs base size = some r) :
    range_subset base size r.base r.size = true := by
  induction rs with
  | nil => simp [matching_pma_region_bits_range] at h
  | cons x xs ih =>
    rw [matching_pma_region_bits_range] at h
    split at h
    · cases Option.some.inj h
      assumption
    · exact ih h

private theorem within_matched_bank (rs : List PMA_Region) (a : PAddr) (n : Nat)
    (r : PMA_Region) (bound : (bankOfPMA r).limit < 2^64) (hn : 0 < n) (hp : n ≤ 4096)
    (h : matching_pma_region rs (.Physaddr a) n = some r) :
    (bankOfPMA r).contains a n := by
  unfold matching_pma_region at h
  have hr := matched_range _ _ _ _ h
  have hs : BitVec.extractLsb' 0 64 (BitVec.ofInt (0 + 64 + 1) (n : Int)) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    omega
  simp only [range_subset, zopz0zIzJ_u, zero_extend, bits_of_physaddr, to_bits, get_slice_int,
    Sail.BitVec.zeroExtend, Sail.BitVec.toNatInt, Bool.and_eq_true, decide_eq_true_eq, hs,
    Int.ofNat_eq_natCast, Int.ofNat_le] at hr
  simp only [bankOfPMA, RamBank.contains, RamBank.limit] at bound ⊢
  obtain ⟨h₁, h₂, h₃⟩ := hr
  have ha : a.toNat < 2^64 := a.isLt
  have hb : r.base.toNat < 2^64 := r.base.isLt
  have hw : n < 2^64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt bound] at h₁ h₂ h₃
  constructor <;> omega

/-- All machine and supervisor claim registers fit in the fixed PLIC aperture. -/
def MachineConfig.plicFits (m : MachineConfig) : Prop :=
  ∀ c, c < 2 * m.harts → 0x200004 + 0x1000 * c + 4 ≤ plicSize

theorem MachineConfig.plicFits_iff (m : MachineConfig) : m.plicFits ↔ m.harts ≤ 256 := by
  unfold MachineConfig.plicFits plicSize
  constructor
  · intro h
    by_cases hsmall : m.harts ≤ 256
    · exact hsmall
    have := h 512 (by omega)
    omega
  · intro h c hc
    omega

variable [platform : Board]

/-- The board PMA selects its RAM entry exactly for accesses wholly in RAM,
including accesses near a boundary or a wraparound. -/
theorem bootFacts.pma_iff {img : BootImage} {s : MState} (hb : bootFacts img s)
    (cpu : CPU) (a : PAddr) (n : Nat) (hn : 0 < n) (hp : n ≤ 4096) :
    matching_pma_region (s.regs cpu .pma_regions) (.Physaddr a) n = some ramRegion ↔
      machine.ram.contains a n := by
  refine ⟨fun h => ?_, fun ha => hb.pma_match cpu ha hn hp⟩
  have hr := within_matched_bank _ _ _ _ (by rw [bootPMA_ram]; exact ramLimit_lt) hn hp h
  rwa [bootPMA_ram] at hr

theorem powerFork_length (gen : Nat) :
    (powerFork gen).length = machine.harts + DevId.all.length := by
  simp [powerFork, cpus, NCPU]

/-- The bus reaches each advertised PLIC context, and the PLIC decodes its
claim register at the expected offset for both reads and writes. -/
theorem Plic.claim_address (fits : machine.plicFits) (c : Nat) (hc : c < Plic.nctx)
    (p : PlicState) (v : BitVec 32) :
    let off := 0x200004 + 0x1000 * c
    devDecode (BitVec.ofNat 64 (plicBase + off)) = some (.plic, off) ∧
      Plic.read p off = some (Plic.claim p c) ∧
      Plic.write p off v = some (Plic.complete p v.toNat) := by
  have hcount := machine.plicFits_iff.mp fits
  have hlim := fits c hc
  unfold Plic.nctx NCPU at hc
  unfold plicSize at hlim
  let off := 0x200004 + 0x1000 * c
  have e : Plic.claimCtx off = some c := by
    unfold Plic.claimCtx Plic.nctx NCPU off
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have a : Plic.prioSrc off = none := by
    unfold Plic.prioSrc Plic.nsrc off
    rw [ite_eq_right (by omega)]
  have b : Plic.pendingWidx off = none := by
    unfold Plic.pendingWidx Plic.nwords off
    rw [ite_eq_right (by omega)]
  have d : Plic.enableCtx off = none := by
    unfold Plic.enableCtx Plic.nctx NCPU off
    rw [ite_eq_right (by omega)]
  have t : Plic.threshCtx off = none := by
    unfold Plic.threshCtx off
    rw [ite_eq_right (by omega)]
  refine ⟨?_, ?_⟩
  · simp only [devDecode, BitVec.toNat_ofNat, uartBase, uartSize, plicBase, plicSize]
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp
  · unfold off at a b d t e
    simp only [Plic.read, Plic.write, a, b, d, t, e, and_self]

end MachCSL
