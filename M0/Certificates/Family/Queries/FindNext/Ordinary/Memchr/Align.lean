import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Spec

/-! The aligned prefix length is the machine delta. It is always less
than one word, including when the node starts unaligned. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536


def leadBytes (p : PAddr) := (Ascii.delta p).toNat

theorem leadEq (p : PAddr) : addr (leadBytes p) = Ascii.delta p := by
  simp [addr,leadBytes]

theorem shortLead (p : PAddr) : leadBytes p < 8 := by
  let x := (p+7).toNat % 8
  have low : x < 8 := Nat.mod_lt _ (by decide)
  have same : Ascii.delta p = 7-addr x := by
    unfold Ascii.delta
    rw [Value.low]
    change (p+7)-addr x-p = _
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc p,
      BitVec.add_comm _ (-p),←BitVec.add_assoc,BitVec.add_left_neg,BitVec.zero_add]
    exact (BitVec.sub_eq_add_neg _ _).symm
  rw [leadBytes,same,BitVec.toNat_sub_of_le
    (by change (addr x).toNat ≤ 7;rw [natEq (show x < 2^64 by omega)];exact Nat.le_of_lt_succ low)]
  change 7 - _ < 8
  omega

theorem leading (p : PAddr) : (p + addr (leadBytes p)).toNat % 8 = 0 := by
  apply Ascii.aligned (p:=p) (i:=leadBytes p)
  change (Ascii.delta p - addr (leadBytes p)) &&& 7 = 0
  rw [leadEq,BitVec.sub_self]
  rfl

theorem pointer (p : PAddr) :
    ((p + 7) &&& (-8)) = p + addr (leadBytes p) := by
  rw [leadEq,Ascii.delta,BitVec.add_comm p (_-_),BitVec.sub_add_cancel]

theorem already (p : PAddr) :
    ((p+7) &&& (-8)) = p ↔ leadBytes p = 0 := by
  refine ⟨fun eq => ?_,fun eq => ?_⟩
  · rw [leadBytes,Ascii.delta,eq,BitVec.sub_self];rfl
  rw [pointer p,eq]
  exact BitVec.add_zero _

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
