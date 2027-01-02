import MachCSL.Supervisor.Translate
import MachCSL.WpBootDual

/-! The replacement kernel image uses global, supervisor-only RWX
leaves. A fetch or data load can set A and preserves D. The RX/RW
policy for KPerm remains separate from these bootstrap permissions. -/
namespace MachCSL.BootFetch
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

inductive Operation
  | instr
  | load
  | store
  | atomic

def Operation.access : Operation → MemoryAccessType mem_payload
  | .instr => .InstructionFetch ()
  | .load => .Load .Data
  | .store => .Store .Data
  | .atomic => .Atomic (.AMOSWAP,true,false,.Data,.Data)

theorem Operation.allowed (kind : Operation) : kernelAccess kind.access := by
  cases kind
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr (.inl rfl)))

def word (ppn : BitVec 44) (a d : BitVec 1) : BitVec 64 :=
  pteSetAD (mkPte ppn 0x2f) a d

theorem canonical (ppn : BitVec 44) (a d : BitVec 1) :
    word ppn a d = mkPte ppn (_update_PTE_Flags_D (_update_PTE_Flags_A 0x2f a) d) := by
  rw [word,pteSetAD,flags_of_mkPte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange,Sail.BitVec.updateSubrange',mkPte,BitVec.zeroExtend,
    BitVec.shiftLeft_zero,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes,BitVec.getLsbD_append,hi]
  by_cases lo : i < 8
  · simp [lo]
  simp [lo,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt lo)]

theorem ext (ppn : BitVec 44) (a d : BitVec 1) :
    ext_bits_of_PTE (word ppn a d) = 0#10 := by rw [canonical,ext_of_mkPte]

theorem target (ppn : BitVec 44) (a d : BitVec 1) :
    PPN_of_PTE (word ppn a d) = ppn := by rw [canonical,ppn_of_mkPte]

theorem flags (ppn : BitVec 44) (a d : BitVec 1) :
    BitVec.extractLsb' 0 8 (word ppn a d) =
    _update_PTE_Flags_D (_update_PTE_Flags_A 0x2f a) d := by
  change Sail.BitVec.extractLsb (word ppn a d) 7 0 = _
  rw [canonical,flags_of_mkPte]

theorem leaf (ppn : BitVec 44) (a d : BitVec 1) :
    pte_is_non_leaf (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (word ppn a d))) = false := by
  rw [flags]
  revert a d
  decide

theorem globalBit (ppn : BitVec 44) (a d : BitVec 1) :
    (_get_PTE_Flags_G (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (word ppn a d))) == 1#1) = true := by
  rw [flags]
  revert a d
  decide

theorem valid (ppn : BitVec 44) (a d : BitVec 1) :
    pte_is_invalid (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (word ppn a d))) 0#10 .S_Stage =
      Pure.pure false := by
  rw [flags]
  rcases bv1_cases a with rfl|rfl <;> rcases bv1_cases d with rfl|rfl <;> rfl

theorem permits (kind : Operation) (ppn : BitVec 44) (a d : BitVec 1) (mxr do_sum : Bool) (e : BitVec 10) (u : Unit) :
    check_PTE_permission kind.access .Supervisor .S_Stage mxr do_sum
        (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (word ppn a d))) e u =
      pure (PTE_Check.PTE_Check_Success ()) := by
  rw [flags]
  cases kind <;> rcases bv1_cases a with rfl|rfl <;> rcases bv1_cases d with rfl|rfl <;> rfl

open SupervisorLeaf (changes dirty)

def updated (kind : Operation) (ppn : BitVec 44) (a d : BitVec 1) :=
  if changes a d kind.access then some (word ppn 1 (dirty d kind.access)) else none

theorem updateBits (kind : Operation) (ppn : BitVec 44) (a d : BitVec 1) :
    update_PTE_Bits (word ppn a d) kind.access .S_Stage = pure (updated kind ppn a d) := by
  rw [word,update_PTE_Bits_pteSetAD _ a d kind.access (by cases kind <;> rfl)]
  cases kind <;> rcases bv1_cases a with rfl|rfl <;> rcases bv1_cases d with rfl|rfl <;> rfl

end MachCSL.BootFetch
