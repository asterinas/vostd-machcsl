import M0.Runtime.Allocation.Allocate

/-! Addresses used in copy_bsp_for_ap. Inputs for the linked early
mapping must fit in the 512 GiB linear window. The source uses the
higher kernel mapping and the destination uses the direct map. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Report

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

def linearLimit := 2^39
def sourcePA := KA.highPA KA.cpuLocal
def wordAt (a : PAddr) (j : Nat) := a + BitVec.ofNat 64 (8*j)

def direct (a : PAddr) := Rust.linearVA a

theorem direct_eq {a : PAddr} (h : a.toNat ≤ linearLimit) :
    (direct a).toNat = 0xffff800000000000 + a.toNat := by
  unfold linearLimit at h
  change (0xffff800000000000 + a.toNat) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem direct_add (a : PAddr) (n : PAddr) : direct (a + n) = direct a + n :=
  (BitVec.add_assoc _ _ _).symm

theorem wordAt_succ (a : PAddr) (i : Nat) : wordAt a (i+1) = wordAt a i + 8 := by
  rw [wordAt, wordAt, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
  rfl

theorem wordAt_eq {a : PAddr} {i : Nat} (h : a.toNat + 8 * i < 2^64) :
    (wordAt a i).toNat = a.toNat + 8 * i := by
  rw [wordAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
    Nat.mod_eq_of_lt h]

theorem linear {a : PAddr} {bank : RamBank} (hi : a.toNat < linearLimit)
    (align : a.toNat % 8 = 0) (inside : bank.contains a 8) :
    physical (direct a) = a ∧ Early.legal (direct a) 8 bank = true := by
  have eq := direct_eq (Nat.le_of_lt hi)
  unfold linearLimit at hi
  have phys : physical (direct a) = a := by
    rw [physical, ite_eq_right (by omega), physLinear, direct, Rust.linearVA,
      BitVec.add_comm, BitVec.add_sub_cancel]
  refine ⟨phys, ?_⟩
  simp only [Early.legal, phys, mapped, ite_eq_right (show ¬0xffffffff80200000 ≤ (direct a).toNat by omega),
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, align⟩, inside⟩

/-- A copy destination must be mapped and backed by this bank. It need not
lie in the low pool, or in the contiguous AP region of the boot layout. -/
structure Page (b : BootConfig) (d : PAddr) : Prop where
  low : (table b).toNat ≤ d.toNat
  high : d.toNat + 4096 ≤ b.ram.limit
  bound : d.toNat + 4096 ≤ linearLimit
  aligned : d.toNat % 4096 = 0

variable {b : BootConfig} {d : PAddr} {i j : Nat}

theorem Plan.page {allowHigh : Bool} (p : Plan b allowHigh) (limit : metaStart b ≤ linearLimit)
    (more : j < b.harts - 1) : Page b (dst b j) := by
  have hj := Nat.le_of_lt more
  have high : (dst b j).toNat + 4096 ≤ metaStart b := by
    rw [p.dst_eq hj, ← step]
    exact pages more
  refine ⟨?_, Nat.le_trans high (Nat.le_trans p.end_le (Nat.le_of_lt p.top.1)),
    Nat.le_trans high limit, ?_⟩
  · rw [p.base, p.dst_eq hj]
    exact Nat.le_trans (Nat.le_add_right _ _) (p.copyBound hj).1
  rw [p.dst_eq hj, p.dst_aligned]

theorem Plan.slotLegal {allowHigh : Bool} (p : Plan b allowHigh) (limit : copiesStart b ≤ linearLimit)
    (more : j < b.harts - 1) :
    physical (direct (slot b j)) = slot b j ∧ Early.legal (direct (slot b j)) 8 b.ram = true := by
  have hit := p.slot_end more
  have hi := Nat.le_trans hit (Nat.le_add_right _ ((b.harts - 1)*localBytes))
  change (slot b j).toNat + 8 ≤ metaStart b at hi
  have bot := p.bottom
  have top := p.top.1
  have endlt := p.end_le
  refine linear (a := slot b j) (by omega) ?_ ⟨?_, by omega⟩
  · rw [p.slot_eq (Nat.le_of_lt more), p.base]
    have := p.layout.kernelPage
    omega
  rw [p.slot_eq (Nat.le_of_lt more)]
  omega

namespace Page
variable (q : Page b d)
include q

theorem top : d.toNat + 4096 ≤ 2^39 := q.bound

theorem dstWord (hi : i ≤ 512) : (wordAt d i).toNat = d.toNat + 8 * i := by
  have := q.top
  exact wordAt_eq (by omega)

theorem linearWord (hi : i ≤ 512) :
    (wordAt (direct d) i).toNat = 0xffff800000000000 + d.toNat + 8 * i := by
  have := q.top
  have bot := direct_eq (a := d) (by unfold linearLimit; omega)
  rw [wordAt_eq (by omega), bot]

theorem directAligned : (direct d).toNat % 8 = 0 := by
  have := q.top
  have := q.aligned
  rw [direct_eq (by unfold linearLimit; omega)]
  omega

theorem dstLegal {allowHigh : Bool} (p : Plan b allowHigh) (hi : i < 512) :
    physical (wordAt (direct d) i) = wordAt d i ∧ Early.legal (wordAt (direct d) i) 8 b.ram = true := by
  have low := q.low
  have high := q.high
  have lim := q.top
  have a := q.aligned
  have bot := p.bottom
  have atI := q.dstWord (Nat.le_of_lt hi)
  rw [show wordAt (direct d) i = direct (wordAt d i) from (direct_add _ _).symm]
  exact linear (by unfold linearLimit; omega) (by omega) ⟨by omega, by omega⟩

end Page

theorem src_eq (hi : i ≤ 512) : (wordAt sourcePA i).toNat = sourcePA.toNat + 8 * i :=
  wordAt_eq (by
    have : sourcePA.toNat < 2^32 := by decide +kernel
    omega)

theorem Plan.srcLegal {allowHigh : Bool} (p : Plan b allowHigh) (hi : i < 512) :
    physical (wordAt KA.cpuLocal i) = wordAt sourcePA i ∧ Early.legal (wordAt KA.cpuLocal i) 8 b.ram = true := by
  have base : 0x80200000 ≤ sourcePA.toNat ∧ sourcePA.toNat + 4096 ≤ 0x80290000 ∧
      sourcePA.toNat % 8 = 0 := by decide +kernel
  have bot : KA.cpuLocal.toNat = 0xffffffff00000000 + sourcePA.toNat := by decide +kernel
  have virt := wordAt_eq (a := KA.cpuLocal) (i := i) (by omega)
  have phys := src_eq (Nat.le_of_lt hi)
  have eq : physical (wordAt KA.cpuLocal i) = wordAt sourcePA i := by
    rw [physical, ite_eq_left (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [Mapped.phys, BitVec.toNat_sub, virt, phys]
    rw [show (0xffffffff00000000 : PAddr).toNat = 0xffffffff00000000 by decide]
    omega
  refine ⟨eq, p.legal _ _ ?_⟩
  simp only [Early.legal, eq, mapped, ite_eq_left (show 0xffffffff80200000 ≤
    (wordAt KA.cpuLocal i).toNat by omega), Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
  change 0x80200000 ≤ (wordAt sourcePA i).toNat ∧ (wordAt sourcePA i).toNat + 8 ≤ 0x80290000
  omega

end M0.Runtime.Allocation
