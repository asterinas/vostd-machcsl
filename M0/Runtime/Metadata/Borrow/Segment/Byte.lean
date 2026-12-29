import M0.Runtime.Metadata.Borrow.Segment.Cell

/-! The leaf check borrows a whole PTE, loads its first byte and
masks the valid bit. The same rule covers fresh and existing tables. -/
namespace M0.Runtime.Metadata.Borrow.Segment.Cell
open MachCSL M0.Early Allocation
open PadIntegral (Read)

theorem byte {va pa : PAddr} {bank : RamBank} (s : State) (pte : PAddr)
    (legal : Early.legal va 8 bank = true) (eq : physical va = pa) :
    Read bank (Skip.withEntry pa pte s).mem va 1 (nthByte (n := 8) pte 0) := by
  refine ⟨?_,?_⟩
  · simp only [Early.legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,RamBank.contains]
      at legal ⊢
    exact ⟨⟨⟨legal.1.1.1,Nat.mod_one _⟩,Nat.mod_one _⟩,legal.2.1,Nat.le_trans (by omega) legal.2.2⟩
  rw [eq]
  apply (head_word (s := ⟨pa,8,nthByte (n := 8) pte⟩) (by simp [Span.covers])).mpr
  rw [Span.read,Span.offset]
  simp [Early.read]

theorem validBit (pte : PAddr) :
    (nthByte (n := 8) pte 0).setWidth 64 &&& 1 = pte &&& 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases h : i = 0
  · subst i; simp [nthByte]
  simp [BitVec.getLsbD_and,BitVec.getLsbD_one,h]

end M0.Runtime.Metadata.Borrow.Segment.Cell
