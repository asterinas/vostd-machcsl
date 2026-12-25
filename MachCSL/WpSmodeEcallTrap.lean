import MachCSL.WpSmodeCycleT
import MachCSL.WpMmodeMret

/-! A supervisor ECALL with cause 9 handled in machine mode.
All trap registers written by the Sail trap handler remain owned,
including the two hypervisor payload registers and trigger state. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-- Preserve the cleared landing-pad state, save MIE, clear it,
and record the calling privilege as non-virtual supervisor. -/
def ecallMstatus (ms : BitVec 64) : BitVec 64 :=
  let m := Sail.BitVec.updateSubrange ms 41 41 0#1
  let m := Sail.BitVec.updateSubrange m 7 7 (_get_Mstatus_MIE m)
  let m := Sail.BitVec.updateSubrange m 3 3 0#1
  let m := Sail.BitVec.updateSubrange m 12 11 1#2
  let m := Sail.BitVec.updateSubrange m 39 39 0#1
  Sail.BitVec.updateSubrange m 38 38 0#1

/-- The saved PC points at the ECALL. Advancing it is firmware work. -/
def ecallConf (c : MConf) (pc : BitVec 64) : MConf :=
  { c with mstatus := ecallMstatus c.mstatus, mepc := pc }

def ecallTcontrol (tc : BitVec 64) : BitVec 64 :=
  _update_TControl_mte (_update_TControl_mpte tc (_get_TControl_mte tc)) 0#1

def mTrapCells (cpu : CPU) (vec tc cause val val2 inst : BitVec 64) : IProp GF := iprop%
  Register.mtvec ↦ᵣ[cpu] vec ∗ Register.tcontrol ↦ᵣ[cpu] tc ∗ Register.mcause ↦ᵣ[cpu] cause ∗
  Register.mtval ↦ᵣ[cpu] val ∗ Register.mtval2 ↦ᵣ[cpu] val2 ∗ Register.mtinst ↦ᵣ[cpu] inst

abbrev supervisorEcall : ExceptionContext :=
  ⟨.E_S_EnvCall (), false, 0#64, none, none, 0#5, none⟩

private theorem ecallCause (cause : BitVec 64) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange cause 63 63
      (bool_to_bit (trapCause_is_interrupt (.Exception supervisorEcall)))) 62 0
      (BitVec.setWidth 63 (trapCause_bits (.Exception supervisorEcall))) = 9#64 := by
  change 0x8000000000000000#64 &&& (0x7fffffffffffffff#64 &&& cause ||| 0#64) ||| 9#64 = _
  rw [BitVec.or_zero, ← BitVec.and_assoc,
    show 0x8000000000000000#64 &&& 0x7fffffffffffffff#64 = 0#64 by decide,
    BitVec.zero_and, BitVec.zero_or]

/-- This hart is already in non-virtual S mode, so `hedeleg` cannot
redirect the call. Only bit 9 of `medeleg` is needed. -/
theorem swp_exception_delegatee_ecall (cpu : CPU) (md : BitVec 64)
    (hmd : md.getLsbD 9 = false) (Φ : Privilege → IProp GF) :
    hwConfig cpu ∗ Register.medeleg ↦ᵣ[cpu] md ∗ Register.cur_privilege ↦ᵣ[cpu] .Supervisor ∗
    ▷ (Register.medeleg ↦ᵣ[cpu] md -∗ Register.cur_privilege ↦ᵣ[cpu] .Supervisor -∗ Φ .Machine)
    ⊢ swp cpu (exception_delegatee (.E_S_EnvCall ()) .Supervisor) Φ := by
  iintro ⟨#Hhw, Hmedeleg, Hcur_privilege, HΦ⟩
  unfold exception_delegatee
  have hb : (if _h : BitVec.ofBool md[9]! = 1#1 then true else false) = false := by
    rw [getElem!_pos md 9 (by decide), ← BitVec.getLsbD_eq_getElem, hmd]
    rfl
  swp_run 1
  iapply swp_readReg_any_bind
  inext
  iintro %hedeleg
  swp_run 40
  try split <;> swp_run 40
  all_goals iapply HΦ $$ Hmedeleg Hcur_privilege

@[sail_facts] theorem ecall_mtval2 : csr_name_map_backwards "mtval2" = pure 0x34b#12 := rfl
@[sail_facts] theorem ecall_mtinst : csr_name_map_backwards "mtinst" = pure 0x34a#12 := rfl

/-- Run the actual trap handler and return the direct vector address. -/
theorem swp_ecall_machine (cpu : CPU) (c : MConf)
    (pc vec tc cause val val2 inst : BitVec 64)
    (hdir : BitVec.extractLsb' 0 2 vec = 0#2) (Φ : BitVec 64 → IProp GF) :
    confCells cpu (DFrac.own 1) .Supervisor c ∗ mTrapCells cpu vec tc cause val val2 inst ∗
    ▷ (confCells cpu (DFrac.own 1) .Machine (ecallConf c pc) -∗
        mTrapCells cpu vec (ecallTcontrol tc) 9 0 0 0 -∗ Φ vec)
    ⊢ swp cpu (trap_handler .Machine (.Exception supervisorEcall) pc) Φ := by
  unfold mTrapCells
  iintro ⟨HmConf, ⟨Hmtvec, Htcontrol, Hmcause, Hmtval, Hmtval2, Hmtinst⟩, HΦ⟩
  conf_cases HmConf
  have hbase := stvecDirect_base vec hdir
  have hc := ecallCause cause
  have hgen : generate_trap_event (.Exception supervisorEcall) = pure () := rfl
  have ht2 : tval supervisorEcall.excinfo2 = 0#64 := rfl
  have hti : tval supervisorEcall.excinst = 0#64 := rfl
  have hx : tval (xtval_exception_value supervisorEcall.trap supervisorEcall.excinfo) = 0#64 := rfl
  have hg : xtval_is_gva supervisorEcall = false := rfl
  unfold trap_handler trap_handler_inner
  rw [hgen]
  swp_run 220
  iapply swp_bind
  iapply swp_fetch_reentrance_S cpu c.medeleg _
  iframe Hmstatus
  iintro %reentrant Hmstatus
  swp_run 40
  swp_triggers
  swp_triggers
  swp_run 260
  swp_triggers
  swp_run 40
  ihave HmConf := confCells_intro cpu (DFrac.own 1) .Machine (ecallConf c pc)
    $$ [Hcur_privilege Hhart_state Hmstatus Hmie Hmideleg Hmedeleg Hmepc Hsatp Hmenvcfg Hmcounteren
        Hmtimecmp Hstimecmp Hpmpcfg_n Hpmpaddr_n]
  case' _ =>
    simp only [ecallConf, ecallMstatus, _get_Mstatus_MIE, Sail.BitVec.extractLsb, BitVec.extractLsb,
      Nat.reduceSub, Nat.reduceAdd, show privLevel_to_bits .Supervisor = 1#2 from rfl,
      show bool_to_bit (privLevel_is_virtual .Supervisor) = 0#1 from rfl,
      show bool_to_bit false = 0#1 from rfl]
    iframe
    iexact Hhw
  iapply HΦ $$ HmConf [Hmtvec Htcontrol Hmcause Hmtval Hmtval2 Hmtinst]
  simp only [ecallTcontrol]
  iframe

/-- Resolve exception delegation and run the direct M-mode handler. -/
theorem swp_exception_handler_ecall (cpu : CPU) (c : MConf)
    (hmd : c.medeleg.getLsbD 9 = false) (pc vec tc cause val val2 inst : BitVec 64)
    (hdir : BitVec.extractLsb' 0 2 vec = 0#2) (Φ : BitVec 64 → IProp GF) :
    confCells cpu (DFrac.own 1) .Supervisor c ∗ mTrapCells cpu vec tc cause val val2 inst ∗
    ▷ (confCells cpu (DFrac.own 1) .Machine (ecallConf c pc) -∗
        mTrapCells cpu vec (ecallTcontrol tc) 9 0 0 0 -∗ Φ vec)
    ⊢ swp cpu (exception_handler .Supervisor supervisorEcall pc) Φ := by
  iintro ⟨HmConf, Htrap, HΦ⟩
  conf_cases HmConf
  unfold exception_handler
  rw [show supervisorEcall.trap = .E_S_EnvCall () from rfl]
  iapply swp_bind
  iapply (swp_exception_delegatee_ecall cpu c.medeleg hmd)
  iframe Hhw Hmedeleg Hcur_privilege
  inext
  iintro Hmedeleg Hcur_privilege
  generalize hT : trap_handler = T
  swp_run 10
  subst hT
  conf_intro HmConf
  iapply (swp_ecall_machine cpu c pc vec tc cause val val2 inst hdir)
  iframe HmConf Htrap
  inext
  iexact HΦ

/-- Execute records the privilege and the address of the ECALL. -/
theorem swp_execute_ecall (cpu : CPU) (c : MConf) (pc : BitVec 64)
    (Φ : ExecutionResult → IProp GF) :
    confCells cpu (DFrac.own 1) .Supervisor c ∗ Register.PC ↦ᵣ[cpu] pc ∗
    ▷ (confCells cpu (DFrac.own 1) .Supervisor c -∗ Register.PC ↦ᵣ[cpu] pc -∗
      Φ (.Trap (.Supervisor, supervisorEcall, pc)))
    ⊢ swp cpu (execute (.ECALL ())) Φ := by
  iintro ⟨HmConf, HPC, HΦ⟩
  conf_cases HmConf
  unfold execute
  swp_run 20
  conf_intro HmConf
  iapply HΦ $$ HmConf HPC

end MachCSL
