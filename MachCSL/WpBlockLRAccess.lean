import MachCSL.WpBlockTranslation

namespace MachCSL

variable [platform : Board]

open Sail LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

abbrev dataLR (aq rl : Bool) : MemoryAccessType mem_payload := .LoadReserved (aq, rl, .Data)
abbrev dataSC (aq rl : Bool) : MemoryAccessType mem_payload := .StoreConditional (aq, rl, .Data)

variable (aq rl : Bool)

theorem pmpCheck_dataLR (a : physaddr) (n : Nat) (p : Privilege) :
    pmpCheck a n (dataLR aq rl) p = pmpCheck a n (.Load .Data) p := by
  simp only [pmpCheck, pmpCheckRWX, accessFaultFromAccessType]

theorem pmpCheck_dataSC (a : physaddr) (n : Nat) (p : Privilege) :
    pmpCheck a n (dataSC aq rl) p = pmpCheck a n (.Store .Data) p := by
  simp only [pmpCheck, pmpCheckRWX, accessFaultFromAccessType]

theorem sameTranslationLR : SameTranslation (dataLR aq rl) (.Load .Data) := by
  constructor
  · intros; rfl
  · intros; rfl
  · intro e; cases e <;> rfl
  · rfl
  · intro mode; rfl

theorem sameTranslationSC : SameTranslation (dataSC aq rl) (.Store .Data) := by
  constructor
  · intros; rfl
  · intros; rfl
  · intro e; cases e <;> rfl
  · rfl
  · intro mode; rfl

end MachCSL
