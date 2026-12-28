import M0.Boot.Paging.MappedAddr
import M0.Boot.RustRows
import MachCSL.WpMappedMemNarrow
import MachCSL.WpSmodeFenceFloor
import MachCSL.WpSmodeLh
import MachCSL.WpSmodeJalr

/-! Execution rules for Rust-generated instructions and local reasoning
about physical memory inside a mapped proof. -/

open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

namespace MachCSL
open Sail
open Sail.ArchSem (InstructionEffect)

/-- `jalr rd, imm(rs1)` jumps to `rs1 + sext imm` with bit 0
cleared, link in `rd`. -/
theorem execSpecF_jalrImm (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rd : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap) :
    execSpecPP (GF := GF) cpu dq Privilege.Supervisor c Privilege.Supervisor c
      (instruction.JALR (imm, regidx.Regidx rs1, regidx.Regidx rd))
      pc npc₀ (jumpPc (RegMap.get R rs1 + BitVec.signExtend 64 imm)) (gprFile cpu R) (gprFile cpu (RegMap.set R rd npc₀)) := by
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
    iapply swp_bind
    iapply swp_wX_file (hrd := hrd)
    iframe
    inext
    iintro HF
    swp_run 10
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC HF

/-- Logical word shift, with the shift amount masked to five bits. -/
theorem execSpecF_srlw_raw (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (rd rs1 rs2 : BitVec 5)
    (hrd : rd ≠ 0#5) (R : RegMap) (p : Privilege := Privilege.Supervisor) :
    execSpecPP (GF := GF) cpu dq p c p c
      (instruction.RTYPEW (regidx.Regidx rs2, regidx.Regidx rs1, regidx.Regidx rd, ropw.SRLW))
      pc npc₀ npc₀ (gprFile cpu R)
      (gprFile cpu (RegMap.set R rd (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (RegMap.get R rs1) >>>
          (BitVec.extractLsb' 0 5 (BitVec.extractLsb' 0 32 (RegMap.get R rs2))).toNat)))) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HF, HΦ⟩
  conf_cases HmConf
  unfold execute
  swp_run 30
  iapply swp_bind
  iapply swp_rX_file
  iframe
  iintro HF
  swp_run 30
  iapply swp_bind
  iapply swp_rX_file
  iframe
  iintro HF
  swp_run 30
  iapply swp_bind
  iapply swp_wX_file (hrd := hrd)
  iframe
  inext
  iintro HF
  swp_run 10
  conf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC HF


/-- Focus a mapped instruction on the bytes it actually accesses, then
reconstitute the owner's larger resource at the new value. -/
theorem execSpecPP.memAccess {cpu : CPU} {c : MConf} {pc npc pf : Addr} {i : instruction}
    {T P P' R R' : IProp GF} {r r' : RegMap}
    (h : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      iprop(T ∗ gprFile cpu r ∗ R) iprop(T ∗ gprFile cpu r' ∗ R'))
    (ha : P ⊢ R ∗ (R' -∗ P')) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      iprop(T ∗ gprFile cpu r ∗ P) iprop(T ∗ gprFile cpu r' ∗ P') := by
  intro Φ
  iintro ⟨Hc, Hp, Hn, ⟨HT, Hr, HP⟩, HΦ⟩
  icases ha $$ HP with ⟨HR, Hclose⟩
  iapply (h Φ)
  iframe Hc Hp Hn HT Hr HR
  inext
  iintro Hc Hp Hn ⟨HT, Hr, HR⟩
  iapply HΦ $$ Hc Hp Hn [HT Hr HR Hclose]
  iframe HT Hr
  iapply Hclose $$ HR

end MachCSL

namespace M0.Rust

/-- Normalize a single write under a frame and the high mapping. -/
theorem regWrite [CurCtx] {cpu : CPU} {c : MConf} {pc npc pf : Addr} {i : instruction}
    {P : IProp GF} {r : RegMap} {d : Reg} {v : Addr}
    (h : execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      (gprFile cpu r) (gprFile cpu (r.set d v)))
    (w : Addr) (hv : v = w) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c i pc npc pf
      iprop(T cpu ∗ gprFile cpu r ∗ P) iprop(T cpu ∗ gprFile cpu (r.set d w) ∗ P) := by
  rw [← hv]
  exact (h.frame P).frameL _

/-- Reading SSTATUS and masking SIE gives zero at the bootstrap configuration. -/
theorem sie_clear {c : MConf} (hc : Config (GF := GF) c) :
    lowerMstatus c.mstatus &&& 2#64 = 0 := by
  have h : BitVec.extractLsb' 1 1 (lowerMstatus c.mstatus) = 0#1 :=
    (lower_mstatus_sie _).trans hc.hok.1.2.1.1
  have hb := congrArg (fun x : BitVec 1 => x.getLsbD 0) h
  simp at hb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h1 : i = 1
  · subst i; simp [hb]
  have hz : (2#64).getLsbD i = false := by
    rw [show 2#64 = (1#64 <<< 1) by decide, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 1
    · simp [hlt]
    · have hne : i - 1 ≠ 0 := by omega
      simp [hlt, hne]
  simp [hz]

end M0.Rust
