import MachCSL.WpAluFile

/-! Register-register logical left shift used to turn a buddy order
into its block size. The shift distance uses only the low six bits. -/
namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000 in
/-- `sll rd, rs1, rs2`: a logical left shift by the low six bits of `rs2`. -/
theorem execSpecF_sll (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (rd rs1 rs2 : BitVec 5)
    (hrd : rd ≠ 0#5) (R : RegMap) (p : Privilege := Privilege.Supervisor) :
    execSpecPP (GF := GF) cpu dq p c p c
      (instruction.RTYPE (regidx.Regidx rs2, regidx.Regidx rs1, regidx.Regidx rd, rop.SLL))
      pc npc₀ npc₀ (gprFile cpu R)
      (gprFile cpu (RegMap.set R rd
        (RegMap.get R rs1 <<< (Sail.BitVec.extractLsb (RegMap.get R rs2) 5 0)))) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HF, HΦ⟩
  conf_cases HmConf
  alu_file_r2 hrd

end MachCSL
