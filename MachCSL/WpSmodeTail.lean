import MachCSL.WpSmodeCtl

/-! Indirect supervisor tail calls with a signed byte displacement.
The destination x0 discards the link address. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem execSpecF_tail (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 : BitVec 5) (R : RegMap) :
    execSpecPP (GF := GF) cpu dq Privilege.Supervisor c Privilege.Supervisor c
      (instruction.JALR (imm, regidx.Regidx rs1, regidx.Regidx 0#5))
      pc npc₀ (jumpPc (RegMap.get R rs1 + BitVec.signExtend 64 imm)) (gprFile cpu R) (gprFile cpu R) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HF, HΦ⟩
  conf_cases HmConf
  obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok
  have hupd := update_bit0_eq (RegMap.get R rs1 + BitVec.signExtend 64 imm)
  have hb0 := ofBool_bit0_and_mask (RegMap.get R rs1 + BitVec.signExtend 64 imm)
  unfold execute jumpPc
  swp_run 40
  iapply swp_bind
  iapply swp_rX_file
  iframe
  iintro HF
  swp_run 100
  -- the jump's `Zca` gate branches on the target's bit 1 (both arms jump)
  split
  all_goals
    swp_run 40
    unfold wX_bits wX
    swp_run 10
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC HF

end MachCSL
