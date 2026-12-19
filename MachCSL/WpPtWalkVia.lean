import MachCSL.WpPtWalkOwned

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- At S stage the A/D check is pure for every cached PTE, even if a
client has yet to establish which leaf the entry represents. -/
theorem update_PTE_Bits_pure_S (p : BitVec 64) (acc : MemoryAccessType mem_payload)
    (hpl : accPlain acc) : ∃ r, update_PTE_Bits p acc .S_Stage = Pure.pure r := by
  have h : pteSetAD p (BitVec.extractLsb' 6 1 p) (BitVec.extractLsb' 7 1 p) = p := by
    simp only [pteSetAD, _update_PTE_Flags_A, _update_PTE_Flags_D, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb, BitVec.extractLsb]
    bv_decide
  have hu := update_PTE_Bits_pteSetAD p (BitVec.extractLsb' 6 1 p) (BitVec.extractLsb' 7 1 p) acc hpl
  rw [h] at hu
  exact ⟨_, hu⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`translateAddr` with the hit and the miss as obligations** (`satp` at
Sv39 / ASID 0 / `root`). A hit is usable only when the entry already has the
required A/D bits. Otherwise the model walks `root`, just as on a miss.
In both cases the result must be `ppn` with resource `Q`. The resource `R`
carries whatever both paths need beyond the TLB cell. -/
theorem swp_translateAddr_via [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : SConfKpt (GF := GF) c root sie) (tlb : Tlb) (va : BitVec 64)
    (hcanon : BitVec.signExtend 64 (BitVec.extractLsb' 0 39 va) = va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (ppn : BitVec 44) (R Q : IProp GF)
    (hhit : ∀ (mxr do_sum : Bool) (i : Nat) (ent : TLB_Entry), lookupHit tlb (vpnOf va) (some (i, ent)) →
      update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none →
      ∀ Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu dq Privilege.Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
      (confCells cpu dq Privilege.Supervisor c -∗ Q -∗ Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, ())))
      ⊢ swp cpu (translate_TLB_hit39 0#16 (vpnOf va) acc Privilege.Supervisor mxr do_sum () i ent) Φ)
    (hmiss : ∀ (mxr do_sum : Bool),
      ∀ Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu dq Privilege.Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
      (confCells cpu dq Privilege.Supervisor c -∗ Q -∗ Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, ())))
      ⊢ swp cpu (translate_TLB_miss39 0#16 root (vpnOf va) acc Privilege.Supervisor mxr do_sum ()) Φ)
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
    (confCells cpu dq Privilege.Supervisor c -∗ Q -∗
        Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64 (ppn ++ BitVec.extractLsb' 0 12 va)),
          page_based_mem_type.PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  iintro ⟨HmConf, Htlb, HR, HΦ⟩
  conf_cases HmConf
  have hok0 := hok
  obtain ⟨⟨hpmp, hms, hpmm, hlpe⟩, hmode, hasid, hroot, hadue⟩ := hok
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  unfold translateAddr
  rw [is_shadow_stack_access_kernel acc hacc]
  swp_run 40
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_translationMode_kpt cpu dq c sie root hok0)
  iframe HmConf
  inext
  iintro HmConf
  conf_cases HmConf
  swp_run 80
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_translationMode_kpt cpu dq c sie root hok0)
  iframe HmConf
  inext
  iintro HmConf
  conf_cases HmConf
  swp_run 120
  reduce_closed_widths
  have htr : BitVec.truncate 39 va = BitVec.extractLsb' 0 39 va := by bv_decide
  have hoff : BitVec.extractLsb' 0 12 (BitVec.extractLsb' 0 39 va) = BitVec.extractLsb' 0 12 va := by bv_decide
  simp only [htr, hcanon, beq_self_eq_true, ite_true]
  swp_run 120
  reduce_closed_widths
  have hvpn := extract_vpnOf va
  rw [BitVec.setWidth_eq] at hvpn
  simp only [hvpn, hoff, satp_to_asid_of c.satp hasid, satp_to_ppn_of c.satp root hroot]
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_lookup_TLB_gen cpu tlb (vpnOf va))
  iframe Htlb
  inext
  iintro Htlb %r %hres
  cases r with
  | none =>
    conf_cases HmConf
    swp_run 60
    conf_intro HmConf
    rw [translate_TLB_miss39_eq]
    iapply swp_bind
    iapply (hmiss _ _)
    iframe HmConf Htlb HR
    iintro HmConf HQ
    swp_run 20
    iapply HΦ $$ HmConf HQ
  | some ie =>
    obtain ⟨i, ent⟩ := ie
    obtain ⟨upd, hupd⟩ := update_PTE_Bits_pure_S (tlb_get_pte 8 ent) acc (kernelAccess_plain acc hacc)
    simp only [hupd]
    cases upd with
    | some _ =>
      conf_cases HmConf
      swp_run 60
      conf_intro HmConf
      rw [translate_TLB_miss39_eq]
      iapply swp_bind
      iapply (hmiss _ _)
      iframe HmConf Htlb HR
      iintro HmConf HQ
      swp_run 20
      iapply HΦ $$ HmConf HQ
    | none =>
      swp_run 10
      rw [translate_TLB_hit39_eq]
      iapply swp_bind
      iapply (hhit _ _ i ent hres hupd)
      iframe HmConf Htlb HR
      iintro HmConf HQ
      swp_run 20
      iapply HΦ $$ HmConf HQ

end MachCSL
