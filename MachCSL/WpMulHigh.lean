import MachCSL.WpAluFile

/-! The register-file rule for the complete integer MUL family.
Keep the pure Sail operation in the postcondition, so signedness and
the choice of the low or high half agree with the decoded instruction. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000 in
theorem execSpecF_mul_op (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64)
    (rd rs1 rs2 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap) (op : mul_op)
    (p : Privilege := Privilege.Supervisor) :
    execSpecPP (GF := GF) cpu dq p c p c
      (instruction.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
      pc npc₀ npc₀ (gprFile cpu R) (gprFile cpu (R.set rd
        (mult_to_bits_half op.signed_rs1 op.signed_rs2 (R.get rs1) (R.get rs2) op.result_part))) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HF, HΦ⟩
  conf_cases HmConf
  alu_file_r2 hrd

theorem execSpecF_mulhu (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64)
    (rd rs1 rs2 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (p : Privilege := Privilege.Supervisor) :
    execSpecPP (GF := GF) cpu dq p c p c
      (instruction.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd,
        { signed_rs1 := .Unsigned, signed_rs2 := .Unsigned, result_part := .High }))
      pc npc₀ npc₀ (gprFile cpu R) (gprFile cpu (R.set rd
        (mult_to_bits_half .Unsigned .Unsigned (R.get rs1) (R.get rs2) .High))) :=
  execSpecF_mul_op cpu dq c pc npc₀ rd rs1 rs2 hrd R
    { signed_rs1 := .Unsigned, signed_rs2 := .Unsigned, result_part := .High } p

end MachCSL
