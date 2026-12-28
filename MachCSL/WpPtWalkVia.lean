import MachCSL.WpKptTlb
import MachCSL.WpExclCtx

namespace MachCSL

variable [platform : Board]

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
Sv39, Sv48 or Sv57 / ASID 0 / `root`). A hit is usable only when the entry already has the
required A/D bits. Otherwise the model walks `root`, just as on a miss.
In both cases the result must be `ppn` with resource `Q`. The resource `R`
carries whatever both paths need beyond the TLB cell. -/
theorem PagingMode.swp_translateAddr_via [TorRam] (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : m.SConfKpt (GF := GF) c root sie) (tlb : Tlb) (va : BitVec 64)
    (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (ppn : BitVec 44) (R Q : IProp GF)
    (hhit : ∀ (mxr do_sum : Bool) (i : Nat) (ent : TLB_Entry), lookupHit tlb (m.vpnOf va) (some (i, ent)) →
      update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none →
      ∀ Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu dq Privilege.Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
      (confCells cpu dq Privilege.Supervisor c -∗ Q -∗ Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, ())))
      ⊢ swp cpu (m.translate_TLB_hit 0#16 (m.vpnOf va) acc Privilege.Supervisor mxr do_sum () i ent) Φ)
    (hmiss : ∀ (mxr do_sum : Bool),
      ∀ Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu dq Privilege.Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗ R ∗
      (confCells cpu dq Privilege.Supervisor c -∗ Q -∗ Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, ())))
      ⊢ swp cpu (m.translate_TLB_miss 0#16 root (m.vpnOf va) acc Privilege.Supervisor mxr do_sum ()) Φ)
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
  iapply (m.swp_translationMode_kpt cpu dq c sie root hok0)
  iframe HmConf
  inext
  iintro HmConf
  have hlookup := m.swp_lookup_TLB_gen (GF := GF) cpu tlb (m.vpnOf va)
  have hmisseq := m.translate_TLB_miss_eq
  have hhiteq := m.translate_TLB_hit_eq
  have hvpn := m.extract_vpnOf va
  rw [BitVec.setWidth_eq] at hvpn
  have htr : BitVec.truncate m.width va = BitVec.extractLsb' 0 m.width va := by
    rw [BitVec.truncate_eq_setWidth, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have hoff : BitVec.extractLsb' 0 12 (BitVec.extractLsb' 0 m.width va) = BitVec.extractLsb' 0 12 va := by
    exact BitVec.extractLsb'_extractLsb'_of_le (by cases m <;> decide)
  unfold PagingMode.canonical at hcanon
  have hmode' := m.swp_translationMode_kpt cpu dq c sie root hok0
  cases m
  all_goals
    simp only [PagingMode.satpMode] at hmode' ⊢
    simp only [PagingMode.width, PagingMode.vpnBits, Nat.reduceAdd, Nat.reduceSub]
      at htr hcanon hoff hvpn hlookup hmisseq hhiteq
    conf_cases HmConf
    swp_run 80
    conf_intro HmConf
    iapply swp_bind
    iapply hmode'
    iframe HmConf
    inext
    iintro HmConf
    conf_cases HmConf
    swp_run 120
    reduce_closed_widths
    swp_run 120
    reduce_closed_widths
    simp only [hvpn, hoff, satp_to_asid_of c.satp hasid, satp_to_ppn_of c.satp root hroot]
    conf_intro HmConf
    iapply swp_bind
    iapply hlookup
    iframe Htlb
    inext
    iintro Htlb %r %hres
    cases r with
    | none =>
      conf_cases HmConf
      swp_run 60
      conf_intro HmConf
      erw [hmisseq]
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
        erw [hmisseq]
        iapply swp_bind
        iapply (hmiss _ _)
        iframe HmConf Htlb HR
        iintro HmConf HQ
        swp_run 20
        iapply HΦ $$ HmConf HQ
      | none =>
        swp_run 10
        erw [hhiteq]
        iapply swp_bind
        iapply (hhit _ _ i ent hres hupd)
        iframe HmConf Htlb HR
        iintro HmConf HQ
        swp_run 20
        iapply HΦ $$ HmConf HQ

abbrev swp_translateAddr_via [TorRam] [CurCtx] := PagingMode.sv39.swp_translateAddr_via (GF := GF)

end MachCSL
