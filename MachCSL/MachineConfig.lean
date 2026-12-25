import Std

/-! Geometry of one contiguous DRAM bank. Use natural numbers for the
exclusive end and footprint checks, including at the RV64 address limit.
The selected board must also agree with the PMA table produced by Sail. -/
namespace MachCSL

structure RamBank where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

namespace RamBank

def limit (b : RamBank) := b.base + b.size

structure Valid (b : RamBank) : Prop where
  positive : 0 < b.size
  fits : b.limit ≤ 2^64

def contains (b : RamBank) (a : BitVec 64) (n : Nat) : Prop :=
  b.base ≤ a.toNat ∧ a.toNat + n ≤ b.limit

instance (b : RamBank) (a : BitVec 64) (n : Nat) : Decidable (b.contains a n) := by
  unfold contains
  infer_instance

def Within (small large : RamBank) : Prop :=
  large.base ≤ small.base ∧ small.limit ≤ large.limit

theorem Within.contains {small large : RamBank} (h : small.Within large)
    {a : BitVec 64} {n : Nat} (ha : small.contains a n) : large.contains a n :=
  ⟨Nat.le_trans h.1 ha.1, Nat.le_trans ha.2 h.2⟩

theorem Valid.offset {b : RamBank} (hb : b.Valid) {a : BitVec 64} {n : Nat}
    (ha : b.contains a n) (j : Nat) (hj : j < n) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  have h := hb.fits
  have he := ha.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + j < 2^64 by omega)]

theorem Valid.subrange {b : RamBank} (hb : b.Valid) {a : BitVec 64} {n : Nat}
    (ha : b.contains a n) (j k : Nat) (hj : j < n) (hk : j + k ≤ n) :
    b.contains (a + BitVec.ofNat 64 j) k := by
  unfold contains
  rw [hb.offset ha j hj]
  obtain ⟨lo, hi⟩ := ha
  constructor <;> omega

end RamBank

structure MachineConfig where
  harts : Nat
  ram : RamBank
  deriving DecidableEq, Repr

/-- The board used for the compiled MachCSL machine. The firmware can
advertise a smaller bank and a subset of the harts to its client. -/
abbrev bootMachine : MachineConfig := ⟨8, ⟨0x80000000, 128 * 1024 * 1024⟩⟩

theorem bootRam_valid : bootMachine.ram.Valid := by constructor <;> decide

end MachCSL
