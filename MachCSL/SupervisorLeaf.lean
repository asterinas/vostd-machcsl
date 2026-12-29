import MachCSL.WpKptTlb

/-! Supervisor leaves with a page-local global bit. The page number,
permission, and G bit stay fixed when the hardware sets A and D. -/
namespace MachCSL
open Sail LeanRV64D LeanRV64D.Functions

structure SupervisorLeaf where
  ppn : BitVec 44
  perm : KPerm
  global : Bool

namespace SupervisorLeaf

def flags (l : SupervisorLeaf) : BitVec 8 :=
  if l.global then l.perm.flags ||| 0x20 else l.perm.flags

def word (l : SupervisorLeaf) (a d : BitVec 1) : BitVec 64 :=
  pteSetAD (mkPte l.ppn l.flags) a d

theorem localWord (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) :
    word ⟨ppn,perm,false⟩ a d = kLeaf ppn perm a d := rfl

variable (l : SupervisorLeaf) (a d : BitVec 1)

theorem canonical (l : SupervisorLeaf) (a d : BitVec 1) :
    l.word a d = mkPte l.ppn (_update_PTE_Flags_D (_update_PTE_Flags_A l.flags a) d) := by
  rw [word,pteSetAD,flags_of_mkPte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange,Sail.BitVec.updateSubrange',mkPte,BitVec.zeroExtend,
    BitVec.shiftLeft_zero,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes,BitVec.getLsbD_append,hi]
  by_cases lo : i < 8
  · simp [lo]
  simp [lo,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt lo)]

theorem ppn_word : PPN_of_PTE (l.word a d) = l.ppn := by
  rw [canonical,ppn_of_mkPte]

theorem ext_word : ext_bits_of_PTE (l.word a d) = 0#10 := by
  rw [canonical,ext_of_mkPte]

theorem flags_word : BitVec.extractLsb' 0 8 (l.word a d) =
    _update_PTE_Flags_D (_update_PTE_Flags_A l.flags a) d := by
  change Sail.BitVec.extractLsb (l.word a d) 7 0 = _
  rw [canonical,flags_of_mkPte]

theorem is_leaf :
    pte_is_non_leaf (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (l.word a d))) = false := by
  rw [flags_word]
  obtain ⟨_,perm,g⟩ := l
  simp only [flags]
  cases perm <;> cases g <;> revert a d <;> decide

theorem is_global :
    (_get_PTE_Flags_G (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (l.word a d))) == 1#1) =
      l.global := by
  rw [flags_word]
  obtain ⟨_,perm,g⟩ := l
  simp only [flags]
  cases perm <;> cases g <;> revert a d <;> decide

private theorem checked_bits :
    let fl := Mk_PTE_Flags (BitVec.extractLsb' 0 8 (l.word a d))
    _get_PTE_Flags_V fl = 1#1 ∧ _get_PTE_Flags_R fl = 1#1 ∧
      _get_PTE_Flags_U fl = 0#1 ∧ _get_PTE_Flags_W fl = _get_PTE_Flags_W l.perm.flags ∧
      _get_PTE_Flags_X fl = _get_PTE_Flags_X l.perm.flags := by
  rw [flags_word]
  obtain ⟨_,perm,g⟩ := l
  simp only [flags]
  cases perm <;> cases g <;> revert a d <;> decide

theorem word_valid :
    pte_is_invalid (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (l.word a d))) 0#10 .S_Stage =
      pure false := by
  obtain ⟨v,r,_⟩ := l.checked_bits a d
  unfold pte_is_invalid
  simp only [v,r,l.is_leaf]
  rfl

/-- Global and local entries undergo the same permission check. -/
theorem permission (acc : MemoryAccessType mem_payload)
    (mxr do_sum : Bool) (e : BitVec 10) (u : Unit) :
    check_PTE_permission acc .Supervisor .S_Stage mxr do_sum
        (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (l.word a d))) e u =
    check_PTE_permission acc .Supervisor .S_Stage mxr do_sum
        (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf l.ppn l.perm a d))) e u := by
  obtain ⟨_,r,us,w,x⟩ := l.checked_bits a d
  have loc := checked_bits ⟨l.ppn,l.perm,false⟩ a d
  simp only [localWord] at loc
  obtain ⟨_,r',us',w',x'⟩ := loc
  unfold check_PTE_permission
  simp only [r,us,w,x,r',us',w',x']

end SupervisorLeaf
end MachCSL
