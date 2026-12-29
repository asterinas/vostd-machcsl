import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Runtime.FrameAllocator.Buddy.Address
import M0.Runtime.FrameAllocator.Choose.Code
import M0.Runtime.Format.Rules
import M0.Runtime.PadIntegral.Steps

/-! The allocator implements trailing-zero count with a multiplication
and a 64-byte lookup. Check the multiplier and permutation against the
ELF, and prove the lookup for all nonzero addresses. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL M0.Early M0.Mapped Allocation
open Report (Word)
open Format (Literal)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

/-- LD uses the same signed I-type displacement as ADDI. The execution
proof checks the load and the caller supplies the multiplier word. -/
def factorVA := rv_addr% KA.allocatorSnapshot [rv_pc% KA.addFreeMemory [68],Split.readPC]
def tableVA := rv_addr% KA.allocatorSnapshot [rv_next% Choose.hashPC [3],rv_next% Choose.hashPC [5]]
def factor : PAddr := 0x0218a392cd3d5dbf
def tableBytes : BitVec (8*64) :=
  0x3a3b2a3c332b163d37342c2420170b3e3831351e2f2d251027211b18120c063f3929321536231f0a301d2e0f261a1105281422091c0e190413080d0307020100

structure ImageOK (img : Image) : Prop where
  multiplier : Literal img factorVA 8 factor
  lookup : Literal img tableVA 64 tableBytes

def hash (x : PAddr) := (x * factor) >>> 58

theorem lowBit {a : PAddr} (ne : a ≠ 0) : (-a &&& a) = BitVec.twoPow 64 a.ctz.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have top : a.ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.mpr ne
  have existsBit : (∃ j < i, a.getLsbD j = true) ↔ a.ctz.toNat < i := by
    constructor
    · rintro ⟨j,hj,bit⟩
      by_cases before : j < a.ctz.toNat
      · rw [BitVec.getLsbD_false_of_lt_ctz before] at bit
        contradiction
      omega
    · exact fun lt => ⟨_,lt,BitVec.getLsbD_true_ctz_of_ne_zero ne⟩
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_neg,BitVec.getLsbD_twoPow,
    decide_eq_true hi,decide_eq_true top,Bool.true_and,existsBit]
  by_cases before : i < a.ctz.toNat
  · simp [BitVec.getLsbD_false_of_lt_ctz before, Nat.ne_of_gt before]
  by_cases same : a.ctz.toNat = i
  · subst i; simp [BitVec.getLsbD_true_ctz_of_ne_zero ne]
  have lt : a.ctz.toNat < i := by omega
  cases a.getLsbD i <;> simp [lt,same]

private theorem tableSpec : ∀ i : Fin 64,
    let j := hash (BitVec.twoPow 64 i.val)
    let a := j + tableVA
    j.toNat < 64 ∧ legal a 1 imageBank = true ∧
    (physical a).toNat = (physical tableVA).toNat+j.toNat ∧
    (nthByte (n := 64) tableBytes j.toNat).setWidth 64 = BitVec.ofNat 64 i.val := by decide +kernel

theorem lookup {img : Image} {m : Memory} (ok : ImageOK img) (ro : ReadOnly img m)
    {a : PAddr} (ne : a ≠ 0) :
    let j := hash (-a &&& a)
    PadIntegral.Read imageBank m (j + tableVA) 1 (nthByte (n := 64) tableBytes j.toNat) ∧
    (nthByte (n := 64) tableBytes j.toNat).setWidth 64 = a.ctz := by
  rw [lowBit ne]
  let j := hash (BitVec.twoPow 64 a.ctz.toNat)
  obtain ⟨small,legal,pa,result⟩ := tableSpec ⟨a.ctz.toNat,BitVec.ctz_lt_iff_ne_zero.mpr ne⟩
  refine ⟨⟨legal,?_⟩,result.trans (by simp)⟩
  change j.toNat < 64 at small
  change (physical (j + tableVA)).toNat = (physical tableVA).toNat + j.toNat at pa
  have cover := View.inside_iff.mpr ok.lookup.1
  simp only [View.Interval.inside,View.area] at cover
  have hit : (constants img).covers (physical (j + tableVA)) 1 = true := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have off : (constants img).offset (physical (j + tableVA)) =
      (constants img).offset (physical tableVA) + j.toNat := by
    unfold Span.offset
    omega
  have byte := nth_read (constants img).bytes ((constants img).offset (physical tableVA)) 64 j.toNat small
  change nthByte ((constants img).read _ 64) _ = _ at byte
  rw [ok.lookup.2] at byte
  have atByte := ro hit
  have eq : (constants img).read (physical (j + tableVA)) 1 = nthByte (n := 64) tableBytes j.toNat := by
    apply read_word
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [off, Nat.add_zero,← byte]
    simp [nthByte]
  rw [eq] at atByte
  exact atByte

end M0.Runtime.FrameAllocator.Buddy
