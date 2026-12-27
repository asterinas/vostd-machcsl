import M0.DeviceTree.Parser.RustFdtBase

/-! The constructor stores header fields as 32-bit integers. Its caller
loads pairs of fields with 64-bit LD instructions. Repackage the same
physical ownership at the wider width. -/

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

namespace MachCSL

/-- Two adjacent little-endian words form one doubleword. -/
theorem bytesPointsTo_join4 (a : Addr) (dq : DFrac) (lo hi : BitVec 32) :
    bytesPointsTo a 4 dq lo ∗ bytesPointsTo (a + 4) 4 dq hi
      ⊢ bytesPointsTo (GF := GF) a 8 dq (hi ++ lo) := by
  have low (i : Nat) (h : i < 4) :
      nthByte (n := 8) (hi ++ lo) i = nthByte (n := 4) lo i :=
    BitVec.extractLsb'_append_eq_of_add_le (by omega)
  have high (i : Nat) :
      nthByte (n := 8) (hi ++ lo) (i + 4) = nthByte (n := 4) hi i := by
    unfold nthByte
    rw [BitVec.extractLsb'_append_eq_of_le (by omega), show 8 * (i + 4) - 32 = 8 * i by omega]
  have addr (i : Nat) :
      a + 4 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 4) := by
    rw [BitVec.add_assoc, Nat.add_comm, BitVec.ofNat_add]
    rfl
  unfold bytesPointsTo ctxBytes
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    Iris.Algebra.BigOpL.bigOpL_cons, Iris.Algebra.BigOpL.bigOpL_nil, addr,
    low 0 (by decide), low 1 (by decide), low 2 (by decide), low 3 (by decide),
    high 0, high 1, high 2, high 3, Nat.reduceAdd]
  iintro ⟨⟨H0, H1, H2, H3, _⟩, H4, H5, H6, H7, _⟩
  iframe H0 H1 H2 H3 H4 H5 H6 H7

end MachCSL

namespace M0.Rust.Fdt

def resultPA : Addr := (KA.stackTop - 0x40)

def packAt (ptr len : Addr) (w : Words) (i : Nat) : Addr :=
  if i = 0 then ptr else if i = 1 then len else w (2 * i - 3) ++ w (2 * i - 4)

def resultPacked (ptr len : Addr) (w : Words) : IProp GF := iprop%
  [∗list] i ∈ List.range 7, bytesPointsTo (resultPA + BitVec.ofNat 64 (8 * i)) 8
    (DFrac.own 1) (packAt ptr len w i)

theorem pack_result (ptr len : Addr) (w : Words) :
    result (GF := GF) ptr len w ⊢ resultPacked ptr len w := by
  unfold result fields resultPacked
  simp +decide only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    Iris.Algebra.BigOpL.bigOpL_cons, Iris.Algebra.BigOpL.bigOpL_nil, packAt, fieldPA, resultPA,
    Nat.reduceMul, Nat.reduceSub, ↓reduceIte, BitVec.ofNat_eq_ofNat,
    KA.stackTop, BitVec.reduceSub, BitVec.reduceAdd, BitVec.add_zero]
  iintro ⟨Hptr, Hlen, H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, _⟩
  iframe Hptr Hlen
  isplitl [H0 H1]
  · iapply (bytesPointsTo_join4 _ (DFrac.own 1) (w 0) (w 1))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    iframe H0 H1
  isplitl [H2 H3]
  · iapply (bytesPointsTo_join4 _ (DFrac.own 1) (w 2) (w 3))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    iframe H2 H3
  isplitl [H4 H5]
  · iapply (bytesPointsTo_join4 _ (DFrac.own 1) (w 4) (w 5))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    iframe H4 H5
  isplitl [H6 H7]
  · iapply (bytesPointsTo_join4 _ (DFrac.own 1) (w 6) (w 7))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    iframe H6 H7
  isplitl [H8 H9]
  · iapply (bytesPointsTo_join4 _ (DFrac.own 1) (w 8) (w 9))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    iframe H8 H9
  iempintro

end M0.Rust.Fdt
