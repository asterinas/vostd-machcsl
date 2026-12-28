import M0.Runtime.Pools.Arena
import M0.Runtime.Allocation.Plan

/-! No wrapping or secondary-pool fallback occurs on a fitting,
page-aligned request. These are the comparisons and masks emitted
by the compiler for the linked early allocator. -/

namespace M0.Runtime.Allocation
open M0.Regions.Normalize
open MachCSL LeanRV64D M0.Allocator M0.Processors

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def mask : PAddr := 0xfffffffffffff000

structure Request (b : Pools.Arena) (tail size : PAddr) : Prop where
  low : 4096 ≤ tail.toNat
  aligned : tail.toNat % 4096 = 0
  positive : 0 < size.toNat
  pages : size.toNat % 4096 = 0
  fits : tail.toNat + size.toNat ≤ b.lowLimit.toNat

namespace Request

variable {b : Pools.Arena} {tail size : PAddr} {j : Nat}

theorem ofFits {n : Nat} (h : Cursor.Fits ⟨tail,b.lowLimit⟩ tail n)
    (lo : 4096 ≤ tail.toNat) : Request b tail (BitVec.ofNat 64 n) := by
  obtain ⟨_,aligned,positive,pages,limit⟩ := h
  have top := b.lowLimit.isLt
  have eq : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  exact ⟨lo,aligned,by rw [eq]; exact positive,by rw [eq]; exact pages,
    by rw [eq]; exact limit⟩

theorem tableRequest {b : BootConfig} {allowHigh : Bool} (p : Plan b allowHigh) (lo : 1 < b.harts) :
    Request b (table b) (BitVec.ofNat 64 (Processors.Request.bytesFor b.harts)) :=
  ofFits (b := b) (p.tableFits lo) (by rw [p.table_eq]; decide +kernel)

theorem pageRequest {b : BootConfig} (p : Plan b) (more : j < b.harts - 1) :
    Request b (dst b j) 4096 := by
  apply ofFits (b := b) (n := 4096) (p.nextFits more)
  rw [p.dst_eq (Nat.le_of_lt more)]
  have h : 4096 ≤ (table b).toNat := by rw [p.table_eq]; decide +kernel
  rw [p.base] at h
  exact Nat.le_trans (Nat.le_trans h (Nat.le_add_right _ _))
    (p.copyBound (Nat.le_of_lt more)).1

theorem exact_mask (x : PAddr) (page : x.toNat % 4096 = 0)
    (_top : x.toNat + 4095 < 2^64) : (x + 4095#64) &&& mask = x := by
  rw [show (x + 4095#64) &&& mask = ((x + 4095#64) >>> 12) <<< 12 from
    (BitVec.shiftLeft_ushiftRight (x := x + 4095#64) (n := 12)).symm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change (((x.toNat + 4095) % 2^64 / 4096) * 4096) % 2^64 = _
  omega

end Request

/-- Arithmetic shared by both choices of pool. No fit assumption is
needed to align the low cursor and compare its end with the limit. -/
structure PageArgs (tail size : PAddr) : Prop where
  aligned : tail.toNat % 4096 = 0
  positive : 0 < size.toNat
  pages : size.toNat % 4096 = 0
  sum : tail.toNat + size.toNat < 2^64

namespace PageArgs
variable {tail size : PAddr} (h : PageArgs tail size)
include h

theorem noWrap : (tail + size).toNat = tail.toNat + size.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h.sum]

theorem small : size.ult (0xfffffffffffff001#64) = true := by
  have := h.pages
  have top := size.isLt
  change decide (size.toNat < 18446744073709547521) = true
  exact decide_eq_true (by omega)

theorem rounded :
    ((tail + 4095).ult tail = false) ∧
    ((tail + 4095) &&& mask = tail) ∧ ((size + 4095) &&& mask = size) := by
  have hi := h.sum
  have pos := h.positive
  have page := h.pages
  refine ⟨?_, Request.exact_mask _ h.aligned (by omega), Request.exact_mask _ h.pages (by omega)⟩
  change decide ((tail.toNat + 4095) % 2^64 < tail.toNat) = false
  exact decide_eq_false (by omega)

theorem monotone : (tail + size).ult tail = false := by
  change decide ((tail + size).toNat < tail.toNat) = false
  rw [h.noWrap]
  exact decide_eq_false (by omega)

end PageArgs

namespace Request
variable {b : Pools.Arena} {tail size : PAddr} (h : Request b tail size)
include h

theorem args : PageArgs tail size :=
  ⟨h.aligned,h.positive,h.pages,Nat.lt_of_le_of_lt h.fits b.lowLimit.isLt⟩

theorem noWrap : (tail + size).toNat = tail.toNat + size.toNat := h.args.noWrap

theorem branches : (tail + size).ult tail = false ∧ b.lowLimit.ult (tail + size) = false := by
  change decide ((tail + size).toNat < tail.toNat) = false ∧
    decide (b.lowLimit.toNat < (tail + size).toNat) = false
  have := h.fits
  rw [h.noWrap]
  exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩

end Request

theorem Plan.advancePage {b : BootConfig} {j : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (more : j < b.harts - 1) :
    dst b j + 4096 = dst b (j+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,p.dst_eq (Nat.le_of_lt more),p.dst_eq more,step]
  change (copyStart b j + 4096) % 2^64 = copyStart b j + 4096
  exact Nat.mod_eq_of_lt (by simpa only [step] using (p.copyBound more).2.2.2)

theorem Plan.advanceTable {b : BootConfig} {allowHigh : Bool} (p : Plan b allowHigh) (lo : 1 < b.harts) :
    table b + BitVec.ofNat 64 (Processors.Request.bytesFor b.harts) = dst b 0 :=
  congrArg Cursor.tail (p.firstCursor lo)

end M0.Runtime.Allocation
