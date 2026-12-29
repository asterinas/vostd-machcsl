import MachCSL.SupervisorLeaf
import MachCSL.WpPtWalkOwned

/-! Hardware A/D updates on an owned supervisor PTE. A successful
walk sets A and, on a write, D. A CAS is required precisely when
at least one of these bits changes. -/
namespace MachCSL.SupervisorLeaf
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def dirty (d : BitVec 1) (acc : MemoryAccessType mem_payload) : BitVec 1 :=
  if accWrites acc then 1 else d

def changes (a d : BitVec 1) (acc : MemoryAccessType mem_payload) : Bool :=
  (d == 0#1 && accWrites acc) || a == 0#1

def writeback (l : SupervisorLeaf) (a d : BitVec 1) (acc : MemoryAccessType mem_payload) :=
  if changes a d acc then some (l.word 1 (dirty d acc)) else none

theorem unchanged {a d : BitVec 1} {acc : MemoryAccessType mem_payload}
    (no : changes a d acc = false) : a = 1 ∧ dirty d acc = d := by
  unfold changes at no
  unfold dirty
  cases h : accWrites acc <;> rcases bv1_cases a with rfl|rfl <;>
    rcases bv1_cases d with rfl|rfl <;> simp_all

theorem updateBits (l : SupervisorLeaf) (a d : BitVec 1) (acc : MemoryAccessType mem_payload)
    (plain : accPlain acc) :
    update_PTE_Bits (l.word a d) acc .S_Stage = pure (l.writeback a d acc) := by
  have eq : (if (d == 0#1 && accWrites acc) then 1#1 else d) = dirty d acc := by
    unfold dirty
    cases accWrites acc <;> rcases bv1_cases d with rfl|rfl <;> rfl
  rw [word,update_PTE_Bits_pteSetAD _ a d acc plain,eq]
  rfl

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
variable [CurCtx]

theorem update (l : SupervisorLeaf) (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (addr : BitVec 64) (ok : pteAddrOk addr) (a d : BitVec 1)
    (u : Unit) (Φ : Result (Option (BitVec 64)) PTW_Error → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo addr 8 (DFrac.own 1) (l.word a d) ∗
    (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗
      bytesPointsTo addr 8 (DFrac.own 1) (l.word 1 (dirty d acc)) -∗
      Φ (.Ok (l.writeback a d acc)))
    ⊢ swp cpu (update_and_write_pte (.Physaddr addr) 8 (l.word a d) acc .S_Stage u) Φ := by
  iintro ⟨Hc,Htok,Hleaf,HΦ⟩
  unfold update_and_write_pte
  rw [l.updateBits _ _ _ (kernelAccess_plain acc hacc)]
  unfold writeback
  cases changed : changes a d acc
  · obtain ⟨ha,hd⟩ := unchanged changed
    rw [ha,hd]
    swp_run 20
    iapply HΦ $$ Hc Htok Hleaf
  sail_norm
  iapply swp_bind
  iapply swp_hw_updates_pte_own cpu dq c hadue
  iframe Hc
  inext
  iintro Hc
  sail_norm
  iapply swp_cas_pte_ctx cpu dq c sie hok addr ok.1 ok.2 (l.word a d) (l.word 1 (dirty d acc))
  iframe Hc Htok Hleaf
  inext
  iintro Hc Htok Hleaf
  iapply HΦ $$ Hc Htok Hleaf

end MachCSL.SupervisorLeaf
