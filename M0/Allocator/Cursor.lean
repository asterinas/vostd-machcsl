import M0.InitMemParser

/-! Ownership of an aligned suffix of a boot memory pool. A caller
can skip whole pages for alignment. The proof consumes only the returned
pages and does not assume zero-initialization or enumerate the range. -/
namespace M0.Allocator
open MachCSL Iris Iris.BI M0.Early

structure Cursor where
  tail : PAddr
  limit : PAddr

namespace Cursor

structure Valid (r : FreeRAM) (c : Cursor) : Prop where
  lower : ramBase ≤ c.tail.toNat
  ordered : c.tail.toNat ≤ c.limit.toNat
  upper : c.limit.toNat ≤ ramEnd
  aligned : c.tail.toNat % 4096 = 0
  endAligned : c.limit.toNat % 4096 = 0
  free : ∀ p, c.tail.toNat ≤ p → p < c.limit.toNat → r.free p

/-- Check in natural numbers before forming the machine address. -/
def Fits (c : Cursor) (a : PAddr) (n : Nat) : Prop :=
  c.tail.toNat ≤ a.toNat ∧ a.toNat % 4096 = 0 ∧
  0 < n ∧ n % 4096 = 0 ∧ a.toNat + n ≤ c.limit.toNat

def advance (c : Cursor) (a : PAddr) (n : Nat) : Cursor :=
  ⟨a + BitVec.ofNat 64 n, c.limit⟩

variable {r : FreeRAM} {c : Cursor} {a : PAddr} {n : Nat}

theorem Fits.noWrap (h : c.Fits a n) :
    (c.advance a n).tail.toNat = a.toNat + n := by
  have he := c.limit.isLt
  rw [advance, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by unfold Fits at h; omega),
    Nat.mod_eq_of_lt (show a.toNat + n < 2^64 by unfold Fits at h; omega)]

theorem Valid.inside (hr : Valid r c) (h : c.Fits a n) : inRam a n :=
  ⟨Nat.le_trans hr.lower h.1, Nat.le_trans h.2.2.2.2 hr.upper⟩

theorem Valid.available (hr : Valid r c) (h : c.Fits a n) : M0.available r.free a n :=
  fun p hp he => hr.free p (Nat.le_trans h.1 hp) (Nat.lt_of_lt_of_le he h.2.2.2.2)

theorem Valid.advance (hr : Valid r c) (h : c.Fits a n) :
    Valid (r.takeRange a n) (c.advance a n) := by
  have ht := h.noWrap
  obtain ⟨ha,hb,_,hn,he⟩ := h
  refine ⟨?_, ?_, hr.upper, ?_, hr.endAligned, ?_⟩
  · rw [ht]; exact Nat.le_trans (Nat.le_trans hr.lower ha) (Nat.le_add_right _ _)
  · rw [ht]; exact he
  · rw [ht, Nat.add_mod, hb, hn]
  · intro p hp hq
    rw [ht] at hp
    exact ⟨hr.free p (by omega) hq, Or.inr hp⟩

theorem excluded (r : FreeRAM) (a : PAddr) (n p : Nat)
    (ha : a.toNat ≤ p) (hp : p < a.toNat + n) : ¬(r.takeRange a n).free p := by
  intro h
  have : p < a.toNat ∨ a.toNat + n ≤ p := h.2
  omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Valid.take (hr : Valid r c) (h : c.Fits a n) (real : BootImage) :
    real.pool r.free ⊢@{IProp GF}
      block a n (fun j => real.byte (a.toNat + j)) ∗ real.pool (r.takeRange a n).free := by
  refine real.pool_bytes curCtx a _ n (hr.inside h) ?_ (hr.available h) (fun _ hp => hp)
  intro i hi
  rw [(BootImage.ram_offset (hr.inside h) i hi).2]

end Cursor
end M0.Allocator
