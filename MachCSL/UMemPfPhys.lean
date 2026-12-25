/-
User-mode prefetch translation and physical checks

Translation maps page-walk errors to the prefetch exception context.
PMP entry zero and the RAM PMA region grant an aligned 64-byte prefetch
under the stated platform assumptions.
-/
import MachCSL.UMemPfWalk
import MachCSL.UMemAccess

namespace MachCSL

variable [platform : Board] [TorRam]

variable {mode : PagingMode}

open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

/-! ## §1 The front -/

theorem ume_ssa_pf (c : cbop_zicbop) : is_shadow_stack_access (umoPf c) = (pure false : SailM Bool) := rfl

/-- The prefetch's translation fault (the model's `translationException`
table at `CacheAccess (CB_prefetch c)`). -/
def umePfTexc (c : cbop_zicbop) : PTW_Error → ExceptionType
  | .PTW_Ext_Error e => .E_Extension (ext_translate_exception e)
  | .PTW_No_Access () | .PTW_SSMP_Violation () =>
    match c with
    | .PREFETCH_R => .E_Load_Access_Fault ()
    | .PREFETCH_W => .E_SAMO_Access_Fault ()
    | .PREFETCH_I => .E_Fetch_Access_Fault ()
  | _ =>
    match c with
    | .PREFETCH_R => .E_Load_Page_Fault ()
    | .PREFETCH_W => .E_SAMO_Page_Fault ()
    | .PREFETCH_I => .E_Fetch_Page_Fault ()

theorem ume_texc_pf (c : cbop_zicbop) (f : PTW_Error) :
    translationException (umoPf c) f = (pure (umePfTexc c f) : SailM ExceptionType) := by
  cases c <;> cases f <;> rfl

abbrev umePfException (c : cbop_zicbop) := utrExceptionOf (umePfTexc c)

/-- Prefetches use the same canonical check and page walk as ordinary accesses. -/
theorem ume_pf_translateAddr_canon (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s mode) (va : BitVec 64)
    (c : cbop_zicbop) (hc : utrCanon va mode) :
    runRW D orc s (translateAddr (.Virtaddr va) (umoPf c) .User) =
      (runRW D orc s (utrTranslate s va (umoPf c) mode)).map (fun r =>
        (utrBackOf (umePfTexc c) va r.1, r.2.1, r.2.2)) :=
  utr_translateAddr_canon_of D orc s hp va (umoPf c) (umePfTexc c) (ume_ssa_pf c) (ume_texc_pf c) hc

theorem ume_pf_translateAddr_ok (D : UFoot) (orc orc' : UOrc) (s s' : UWSt) (hp : UtrPins D s mode) (va : BitVec 64)
    (c : cbop_zicbop) (hc : utrCanon va mode) (ppn : BitVec 44) (pbmt : page_based_mem_type)
    (htr : runRW D orc s (utrTranslate s va (umoPf c) mode) = some (.Ok (ppn, pbmt, ()), s', orc')) :
    runRW D orc s (translateAddr (.Virtaddr va) (umoPf c) .User) =
      some (.Ok (.Physaddr (paOf ppn va), pbmt, ()), s', orc') := by
  rw [ume_pf_translateAddr_canon D orc s hp va c hc, htr]
  rfl

theorem ume_pf_translateAddr_err (D : UFoot) (orc orc' : UOrc) (s s' : UWSt) (hp : UtrPins D s mode) (va : BitVec 64)
    (c : cbop_zicbop) (hc : utrCanon va mode) (f : PTW_Error)
    (htr : runRW D orc s (utrTranslate s va (umoPf c) mode) = some (.Err (f, ()), s', orc')) :
    runRW D orc s (translateAddr (.Virtaddr va) (umoPf c) .User) = some (.Err (umePfException c va f, ()), s', orc') := by
  rw [ume_pf_translateAddr_canon D orc s hp va c hc, htr]
  rfl

/-- **A prefetch at a non-canonical address**: `PTW_Invalid_Addr`'s fault;
nothing moves. -/
theorem ume_pf_translateAddr_noncanon (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s mode) (va : BitVec 64)
    (c : cbop_zicbop) (hc : ¬ utrCanon va mode) :
    runRW D orc s (translateAddr (.Virtaddr va) (umoPf c) .User) =
      some (.Err (umePfException c va (.PTW_Invalid_Addr ()), ()), s, orc) :=
  utr_translateAddr_noncanon_of D orc s hp va (umoPf c) (umePfTexc c) (ume_ssa_pf c) (ume_texc_pf c) hc

/-! ## §2 The physical check -/

set_option maxHeartbeats 8000000

/-- Use the same checked PMA lookup for prefetches and ordinary accesses. -/
theorem ume_matching_pma_ram (pa : BitVec 64) (n : Nat) (h : inRam pa n) (hn : 0 < n) (hn' : n ≤ 4096) :
    matching_pma_region bootPMA (physaddr.Physaddr pa) n = some ramRegion :=
  matching_pma_ram_page pa n h hn hn'

theorem ume_pmpCheckRWX_pf (c : cbop_zicbop) : pmpCheckRWX 15#8 (umoPf c) = pure true := by
  cases c <;> rfl

/-- **PMP at User grants a prefetch of RAM** (Rocq `exec_pmpCheck_user_grant_ca`). -/
theorem ume_pmpCheck_pf (D : UFoot) (orc : UOrc) (s : UWSt) (addr : BitVec 64) (width : Nat)
    (hc : D.Dr .pmpcfg_n = true) (ha : D.Dr .pmpaddr_n = true)
    (h0 : pmpEnt0Ok (s.file .pmpcfg_n) (s.file .pmpaddr_n))
    (c : cbop_zicbop) (hram : pmpOk addr width) :
    runRW D orc s (pmpCheck (.Physaddr addr) width (umoPf c) .User) = some (none, s, orc) := by
  exact utr_pmpCheck_ent0 D orc s addr width hc ha h0 _ (ume_pmpCheckRWX_pf c) .User hram

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The prefetch's physical check of a 64-byte RAM block** (Rocq
`exec_pmaCheck_ca`): PMP grants, the RAM region answers; nothing moves. -/
theorem ume_pf_phys_check (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UmaPhys D s) (pa : BitVec 64)
    (hram : inRam pa 64) (hal : pa.toNat % 64 = 0) (c : cbop_zicbop) :
    ∃ r, runRW D orc s (phys_access_check (umoPf c) .PBMT_PMA .User (.Physaddr pa) 64 false) = some (r, s, orc) := by
  have hpmp := ume_pmpCheck_pf D orc s pa 64 hp.pins.dpmpc hp.pins.dpmpa hp.pins.pmp0 c
    (pmpOk_of_inRam hram)
  have hreg := ume_matching_pma_ram pa 64 hram (by decide) (by decide)
  have halign := is_aligned_paddr_of pa 64 (by decide) hal
  have hdpma := hp.pins.dpma
  have hpma := hp.pins.pma
  unfold phys_access_check
  rw [runRW_bind, hpmp, Option.bind_some]
  dsimp only
  unfold pmaCheck
  sail_norm
  simp only [runRW_bind, utr_readReg D _ _ _ hdpma, Option.bind_some, hpma, hreg]
  sail_norm
  simp only [runRW_pure, Option.bind_some]
  refine ⟨.Ok { splittable := .CannotSplit, granule_size_exp := 0 }, ?_⟩
  cases c <;> (
    simp only [umoPf, override_PMA]
    sail_norm
    simp only [runRW_bind, runRW_pure, Option.bind_some, mag_pma_check, halign, Bool.true_or,
      is_mag_applicable_access]
    try sail_norm
    try rfl)

end MachCSL
