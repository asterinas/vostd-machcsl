import MachCSL.PteAtomic
import MachCSL.PteClass
import MachCSL.UWalkRun
import MachCSL.UTranslate

namespace MachCSL

variable [platform : Board] [TorRam]

open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

/-! ## §0 The configuration the walk reads -/

/-- The registers the walk reads, in the footprint, at xv6's values (a fact
of the register file, so it survives every walk step that writes no
register: the byte map and the reservation bit are not part of it).  The
PMP tables are pinned at entry 0 only (`pmpEnt0Ok`, Rocq `pmp_ent0_ok`):
the other entries hold whatever `start()` left, and the check never reads
them. -/
structure UwkPins (D : UFoot) (f : RegFile) : Prop where
  dmisa : D.Dr .misa = true
  dmenv : D.Dr .menvcfg = true
  dpmpc : D.Dr .pmpcfg_n = true
  dpmpa : D.Dr .pmpaddr_n = true
  dpma : D.Dr .pma_regions = true
  dhart : D.Dr .mhartid = true
  dhtif : D.Dr .htif_tohost_base = true
  misa : f .misa = 0x80000000001411AD#64
  menv : f .menvcfg = menvcfgS
  pmp0 : pmpEnt0Ok (f .pmpcfg_n) (f .pmpaddr_n)
  pma : f .pma_regions = bootPMA
  htif : f .htif_tohost_base = none

set_option hygiene false in
/-- Put the pins in the context (the stepper reads them from there). -/
macro "uwk_pins" hp:term:max : tactic => `(tactic| (
  have hpc := $hp
  obtain ⟨hDmisa, hDmenv, hDpmpc, hDpmpa, hDpma, hDhart, hDhtif, hmisa, hmenv, hpmp0, hpma, hhtif⟩ := hpc))

theorem uwk_pmpRange (pa : BitVec 64) (w : Nat) (h : pmpOk pa w) :
    pmpRangeMatch 0 72057594037927932 pa.toNat w = pmpAddrMatch.PMP_Match := by
  unfold pmpOk at h
  unfold pmpRangeMatch
  split
  · rename_i h'; exfalso; simp at h'; omega
  · split
    · rfl
    · rename_i h'; exfalso; simp at h'; omega

theorem uwk_add_ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  simp

theorem uwk_extract_full (x : BitVec 64) : (BitVec.extractLsb 63 0 x : BitVec 64) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb]

set_option hygiene false in
/-- The address facts a physical access to an owned entry needs. -/
macro "uwk_addr" pa:term:max hok:term:max : tactic => `(tactic| (
  have hrange := uwk_pmpRange $pa 8 (pmpOk_of_inRam ($hok).1)
  have hpok := pmpOk_of_inRam ($hok).1
  have hmpma := matching_pma_ram $pa 8 ($hok).1 (by decide) (by decide)
  have hclint := within_clint_ram $pa 8 ($hok).1
  have halign := is_aligned_paddr_of $pa 8 (by decide) ($hok).2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`read_pte` of an owned entry** (Rocq `PtWalkCert` read twin): its
value, the state unchanged. -/
theorem uwk_read_pte (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (pa : BitVec 64)
    (hok : pteAddrOk pa) (w : BitVec 64) (hr : bmRead s.mm pa 8 = some w) :
    runRW D orc s (read_pte (.Physaddr pa) 8) = some (.Ok w, s, orc) := by
  uwk_pins hp
  uwk_addr pa hok
  have hpma : runRW D orc s (pmaCheck (.Physaddr pa) 8 (.Load .PageTableEntry) .PBMT_PMA false) =
      some (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }, s, orc) := by
    unfold pmaCheck
    sail_norm
    simp only [runRW_bind, utr_readReg _ _ _ _ hDpma, Option.bind_some, hpma, hmpma]
    sail_norm
    simp only [runRW_pure, Option.bind_some, utr_assert_true]
    sail_norm
    simp only [halign, mag_pma_check, Bool.true_or]
    sail_norm
    try rfl
  have hc := utr_check_pma_with_pmp_priority_ok D orc s pa 8 _ _ .Supervisor _ _ hpma
  have hm := utr_pmpCheck_ent0 D orc s pa 8 hDpmpc hDpmpa hpmp0 _
    utr_pmpCheckRWX_pteLoad .Supervisor hpok
  have hio : runRW D orc s (within_mmio_readable (.Physaddr pa) 8) = some (false, s, orc) := by
    have hsig : within_sig (.Physaddr pa) 8 = pure false := by
      simp only [within_sig, plat_have_sig]; rfl
    unfold within_mmio_readable
    sail_norm
    simp only [hclint, hsig, within_htif_readable, within_htif_writable,
      Bool.false_eq_true, ↓reduceIte, pure_bind, runRW_bind, runRW_pure, Option.bind_some,
      utr_readReg D orc s _ hDhart, utr_readReg D orc s _ hDhtif, hhtif]
  have hrd : runRW D orc s (read_ram .Read_plain (.Load .PageTableEntry) (.Physaddr pa) 8 false) =
      some ((w, ()), s, orc) := by
    rw [ArchSem.read_ram_plain, runRW_bind]
    have he : runRW D orc s (ArchSem.read (.AK_Read (.Read_plain, .Load .PageTableEntry)) pa 8) =
        some (.ok (w, 0), s, orc) := by
      simp only [ArchSem.read, ArchSem.request, runRW, akIfetch, akExcl, hr,
        show 8 < 2^64 by decide, ↓reduceIte]
      rfl
    rw [he]
    simp only [Option.bind_some, ArchSem.readDone, read_bytes_8, runRW_pure]
    try rfl
  have hrk : read_kind_of_flags false false false = pure .Read_plain := rfl
  unfold read_pte mem_read mem_read_priv_meta checked_mem_read
  sail_norm
  simp only [runRW_bind, hc, Option.bind_some]
  erw [runRW_pure]
  simp only [Option.bind_some]
  simp only [hrk]
  sail_norm
  simp only [untilFuelM]
  try sail_norm
  simp only [utr_assert_true, runRW_bind]
  erw [runRW_pure]
  simp only [Option.bind_some]
  try sail_norm
  simp only [untilFuelM.go]
  sail_norm
  try simp only [runRW_bind]
  rw [hm]
  simp only [Option.bind_some]
  try sail_norm
  repeat (erw [runRW_pure]; simp only [Option.bind_some]; try sail_norm)
  try simp only [runRW_bind]
  rw [hio]
  simp only [Option.bind_some]
  try sail_norm
  try simp only [runRW_bind]
  rw [hrd]
  simp only [Option.bind_some]
  repeat (erw [runRW_pure]; simp only [Option.bind_some]; try sail_norm)
  simp only [MemoryOpResult_drop_meta]
  try rfl

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- The write privilege and PMA check for a whole aligned PTE. -/
theorem uwk_pte_store_check (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file)
    (pa : BitVec 64) (hok : pteAddrOk pa) :
    runRW D orc s (phys_access_check (.Store .PageTableEntry) .PBMT_PMA .Supervisor
      (.Physaddr pa) 8 false) =
      some (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }, s, orc) := by
  uwk_pins hp
  uwk_addr pa hok
  unfold phys_access_check
  rw [runRW_bind, utr_pmpCheck_ent0 D orc s pa 8 hDpmpc hDpmpa hpmp0 _
        utr_pmpCheckRWX_pteStore .Supervisor hpok]
  simp only [Option.bind_some, pmaCheck]
  sail_norm
  simp only [runRW_bind, utr_readReg _ _ _ _ hDpma, Option.bind_some, hpma, hmpma]
  sail_norm
  simp only [runRW_pure, Option.bind_some, utr_assert_true]
  sail_norm
  simp only [halign, mag_pma_check, Bool.true_or]
  sail_norm
  try rfl

/-- Before invoking the successful CAS rule, the private walker checks
the complete PTE. A stale word has no private-frame certificate. -/
theorem uwk_cas_pte (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file)
    (pa : BitVec 64) (hok : pteAddrOk pa) (old new : BitVec 64) :
    runRW D orc s (cas_pte (.Physaddr pa) 8 old new) =
      if bmRead s.mm pa 8 = some old then
        some (.Ok (some new), { s with mm := bmWrite s.mm pa 8 new, rv := false }, orc)
      else none := by
  unfold cas_pte
  rw [runRW_bind, uwk_pte_store_check D orc s hp pa hok]
  simp only [Option.bind_some, bits_of_physaddr]
  rw [sail_write_event, bind_assoc]
  have ze : zero_extend (m := 64) old = old := by unfold zero_extend Sail.BitVec.zeroExtend; simp
  have hw : BitVec.setWidth (8 * 8) new = new := by simp
  rw [ze, hw, write_bytes_8]
  simp only [ArchSem.write, ArchSem.request]
  change runRW D orc s (FreeM.impure _ _) = _
  by_cases h : bmRead s.mm pa 8 = some old
  · have ho := bmOwned_of_read _ _ _ _ h
    simp only [runRW, uwWriteOk, pteExpected, hok.2, h, and_self, decide_true,
      ho, ite_true, show 8 < 2^64 by decide]
    rfl
  · simp [runRW, uwWriteOk, pteExpected, h]

theorem uwk_hw_updates (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) :
    runRW D orc s (hw_updates_pte .S_Stage) = some (true, s, orc) := by
  uwk_pins hp
  uwk_run -bv

theorem uwk_upd_none (D : UFoot) (orc : UOrc) (s : UWSt) (addr : BitVec 64)
    (w : BitVec 64) (acc : MemoryAccessType mem_payload)
    (hu : update_PTE_Bits w acc .S_Stage = pure none) :
    runRW D orc s (update_and_write_pte (.Physaddr addr) 8 w acc .S_Stage ()) =
      some (.Ok none, s, orc) := by
  unfold update_and_write_pte
  rw [hu]
  rfl

theorem uwk_upd_write (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file)
    (pa : BitVec 64) (hok : pteAddrOk pa) (old new : BitVec 64)
    (hr : bmRead s.mm pa 8 = some old) (acc : MemoryAccessType mem_payload)
    (hu : update_PTE_Bits old acc .S_Stage = pure (some new)) :
    runRW D orc s (update_and_write_pte (.Physaddr pa) 8 old acc .S_Stage ()) =
      some (.Ok (some new), { s with mm := bmWrite s.mm pa 8 new, rv := false }, orc) := by
  unfold update_and_write_pte
  rw [hu]
  sail_norm
  simp only [runRW_bind, uwk_hw_updates D orc s hp, Option.bind_some, ite_true]
  sail_norm
  simp only [runRW_bind, uwk_cas_pte D orc s hp pa hok old new, hr, ite_true, Option.bind_some, runRW_pure]
  rfl

/-- Once the retry reads an already updated entry, no write or guest LR
is required. The original reservation hint is unchanged. -/
theorem uwk_upd_keep (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file)
    (pa : BitVec 64) (hok : pteAddrOk pa) (w : BitVec 64)
    (hr : bmRead s.mm pa 8 = some w) (acc : MemoryAccessType mem_payload)
    (hu : update_PTE_Bits w acc .S_Stage = pure none) :
    runRW D orc s (do
      let p ← read_pte (.Physaddr pa) 8
      match p with
      | .Ok word => update_and_write_pte (.Physaddr pa) 8 word acc .S_Stage ()
      | .Err _ => pure (.Err (.PTW_No_Access ()))) = some (.Ok none, s, orc) := by
  rw [runRW_bind, uwk_read_pte D orc s hp pa hok w hr]
  exact uwk_upd_none D orc s pa w acc hu

end MachCSL
