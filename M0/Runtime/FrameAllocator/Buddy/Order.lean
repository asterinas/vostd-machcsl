import M0.Runtime.FrameAllocator.Buddy.Lookup

/-! The RV64 binary uses a parallel bit count because this target has
no CLZ instruction. Relate its shift/OR cascade and byte multiplication
to floor(log2(page count)), for every positive page count. -/
namespace M0.Runtime.FrameAllocator.Buddy
open MachCSL

set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

def mask1 : PAddr := 0x5555555555555555
def mask2 : PAddr := 0x3333333333333333
def mask4 : PAddr := 0x0f0f0f0f0f0f0f0f
def sumBytes : PAddr := 0x0101010101010101

def spread (x : PAddr) : Nat → PAddr
  | 0 => x
  | k+1 =>
    let y := spread x k
    y ||| (y >>> (2^k : Nat))

def byteCount (x : PAddr) : PAddr :=
  let p := x - ((x >>> 1) &&& mask1)
  let q := (p &&& mask2) + ((p >>> 2) &&& mask2)
  ((q + (q >>> 4)) &&& mask4) * sumBytes

def sizeOrder (bytes : PAddr) :=
  (byteCount (~~~(spread (bytes >>> 12) 6)) >>> 56) ^^^ 63

private theorem window (x : PAddr) (k i : Nat) :
    (spread x k).getLsbD i = true ↔ ∃ j, i ≤ j ∧ j < 2^k + i ∧ x.getLsbD j = true := by
  induction k generalizing i with
  | zero =>
    simp only [spread,Nat.pow_zero]
    constructor
    · exact fun h => ⟨i,by omega,by omega,h⟩
    · rintro ⟨j,lower,upper,on⟩
      obtain rfl : j = i := by omega
      exact on
  | succ k ih =>
    rw [spread,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,Bool.or_eq_true,ih,ih,Nat.pow_succ]
    constructor
    · rintro (⟨j,lo,hi,bit⟩|⟨j,lo,hi,bit⟩) <;> exact ⟨j,by omega,by omega,bit⟩
    · rintro ⟨j,lo,hi,bit⟩
      by_cases earlier : j < 2^k + i
      · exact .inl ⟨j,lo,earlier,bit⟩
      · exact .inr ⟨j,by omega,by omega,bit⟩

theorem fill {x : PAddr} (nonzero : x.toNat ≠ 0) :
    spread x 6 = BitVec.ofNat 64 (2^(x.toNat.log2+1)-1) := by
  have top : x.toNat.log2 < 64 := (Nat.log2_lt nonzero).mpr x.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [window,decide_eq_true_eq]
  constructor
  · rintro ⟨j,lo,_,bit⟩
    by_cases ok : i < x.toNat.log2 + 1
    · exact ok
    have beyond : x.toNat.log2 < j := by omega
    have empty := Nat.testBit_lt_two_pow ((Nat.log2_lt nonzero).mp beyond)
    rw [BitVec.testBit_toNat,bit] at empty
    contradiction
  · intro lo
    exact ⟨x.toNat.log2,by omega,by omega,Nat.testBit_log2 nonzero⟩

/-- After filling, the word is one of 64 masks. Checking just these
masks suffices for the count without enumerating any RAM layout. -/
private theorem countMasks : ∀ i : Fin 64,
    ((byteCount (~~~(BitVec.ofNat 64 (2^(i.val+1)-1))) >>> 56) ^^^ 63) =
      BitVec.ofNat 64 i.val := by decide +kernel

theorem sizeOrder_eq {bytes : PAddr} (positive : 4096 ≤ bytes.toNat) :
    sizeOrder bytes = BitVec.ofNat 64 (bytes.toNat / 4096).log2 := by
  have pages : (bytes >>> 12).toNat = bytes.toNat / 4096 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have nz : (bytes >>> 12).toNat ≠ 0 := by omega
  have bound := (Nat.log2_lt nz (k := 64)).mpr (bytes >>> 12).isLt
  rw [sizeOrder,fill nz,← pages]
  exact countMasks ⟨_,bound⟩

end M0.Runtime.FrameAllocator.Buddy
