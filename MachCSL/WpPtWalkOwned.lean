/-
MachCSL: the page walk over an OWNED table (Rocq `UptWalkPt.v`: the user
table, owned outright by the process, walked by the hart that owns it).

`WpPtWalk` walks the kernel's SHARED table, whose entries live in an
invariant and are read through accessors (`kpt_readAU` & co).  A user page
table is not shared: its entry words are the running context's own bytes
(`ctxBytes`), so the walk reads them exactly (no variants), and the
hardware updates `A` and `D` with a compare-and-swap on the exact word.

The V2 S-stage walk with ADUE enabled checks permissions on a cached
entry only when no update is needed. When a cached entry lacks a required bit and ADUE is set, the
walker re-reads the tree before attempting CAS. The owned word therefore
supplies the entire expected value. `swp_cas_pte_ctx` derives its checked
write from `swp_cas_pte_owned` and the supervisor PMP and PMA checks.

`PagingMode.swp_pt_walk_own` walks all levels of Sv39, Sv48 or Sv57.
`PagingMode.swp_translateAddr_own` combines that walk with a TLB lookup
whose premise `tlbVpnOk` is local to the page.
-/
import MachCSL.PteAtomic
import MachCSL.WpPtWalkVia
import MachCSL.WpPteAtomic
import MachCSL.WpExclCtx

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-! ## The entry leaves on owned words -/

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- The physical read of an owned entry (`Load PageTableEntry`). -/
theorem swp_checked_mem_read_pte8_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0) (dq' : DFrac) (w : BitVec (8 * 8))
    (Φ : Result ((BitVec (8 * 8)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 8 dq' w ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa 8 dq' w -∗
        Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (MemoryAccessType.Load mem_payload.PageTableEntry) page_based_mem_type.PBMT_PMA
        Privilege.Supervisor (physaddr.Physaddr pa) 8 false false false false) Φ := by
  iintro ⟨HmConf, Htok, Hb, HΦ⟩
  unfold checked_mem_read
  checked_mem_S_au_prefix pa 8 hram hal
  iapply swp_bind
  iapply (swp_sail_mem_read_plain cpu _ pa 8 curCtx dq' w rfl)
  iframe Htok Hb
  inext
  iintro Htok Hb
  swp_run 60
  conf_intro HmConf
  iapply HΦ $$ HmConf Htok Hb

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- `read_pte` of an owned entry: its value. -/
theorem swp_read_pte_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0) (dq' : DFrac) (w : BitVec (8 * 8))
    (Φ : Result (BitVec (8 * 8)) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 8 dq' w ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa 8 dq' w -∗ Φ (.Ok w))
    ⊢ swp cpu (read_pte (physaddr.Physaddr pa) 8) Φ := by
  iintro ⟨HmConf, Htok, Hb, HΦ⟩
  unfold read_pte mem_read mem_read_priv_meta
  swp_run 20
  iapply swp_bind
  iapply (swp_checked_mem_read_pte8_S_ctx cpu dq c sie hok pa hram hal dq' w)
  iframe HmConf Htok Hb
  inext
  iintro HmConf Htok Hb
  swp_run 20
  simp only [MemoryOpResult_drop_meta]
  iapply HΦ $$ HmConf Htok Hb

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- A V2 PTE comparison and update on a complete owned word. The hardware
checks write permission before trying the atomic commit. -/
theorem swp_cas_pte_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0) (old new : BitVec 64)
    (Φ : Result (Option (BitVec 64)) PTW_Error → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 8 (DFrac.own 1) old ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo pa 8 (DFrac.own 1) new -∗ Φ (.Ok (some new)))
    ⊢ swp cpu (cas_pte (.Physaddr pa) 8 old new) Φ := by
  iintro ⟨HmConf, Htok, Hb, HΦ⟩
  iapply swp_cas_pte_owned cpu pa curCtx old new hal
  conf_cases HmConf
  obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok
  have hpma := matching_pma_ram pa 8 hram (by decide) (by decide)
  have halign := is_aligned_paddr_of pa 8 (by decide) hal
  unfold phys_access_check
  iapply swp_bind
  iapply swpKeep_swp
  iapply (hpmp cpu dq pa 8 _ _ (by simp [kernelAccess]) (pmpOk_of_inRam hram))
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 80
  iframe Htok Hb
  inext
  iintro Htok Hb
  conf_intro HmConf
  iapply HΦ $$ HmConf Htok Hb

/-! ## The walk over owned entries -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A non-leaf pointer with the two RSW bits supplied by its owner.
The walk preserves the whole word, even though Sail ignores RSW. -/
def ptrWithRSW (ppn : BitVec 44) (rsw : BitVec 2) : BitVec 64 :=
  0#10 ++ ppn ++ rsw ++ ptrFlags

section
omit [TorRam]

theorem ptrWithRSW_zero (ppn : BitVec 44) : ptrWithRSW ppn 0 = kPtr ppn := rfl

theorem ptrWithRSW_ppn (ppn : BitVec 44) (rsw : BitVec 2) :
    PPN_of_PTE (ptrWithRSW ppn rsw) = ppn := by
  change BitVec.extractLsb' 10 44 (ptrWithRSW ppn rsw) = ppn
  unfold ptrWithRSW
  bv_decide

theorem ptrWithRSW_flags (ppn : BitVec 44) (rsw : BitVec 2) :
    BitVec.extractLsb' 0 8 (ptrWithRSW ppn rsw) = ptrFlags := by
  unfold ptrWithRSW
  bv_decide

theorem ptrWithRSW_ext (ppn : BitVec 44) (rsw : BitVec 2) :
    ext_bits_of_PTE (ptrWithRSW ppn rsw) = 0#10 := by
  simp only [ext_bits_of_PTE, Mk_PTE_Ext, Sail.BitVec.length, Nat.reduceBEq, ↓reduceIte,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ptrWithRSW]
  bv_decide

end

/-- Follow a single non-leaf entry. -/
theorem PagingMode.swp_pt_walk_ptr_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (base next : BitVec 44) (vpn : BitVec m.vpnBits) (lvl : Nat)
    (acc : MemoryAccessType mem_payload) (mxr do_sum : Bool) (u : Unit) (frac : DFrac)
    (rsw : BitVec 2)
    (hptr : pteAddrOk (pteAddr base (vpnIdx vpn (lvl+1))))
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr base (vpnIdx vpn (lvl+1))) 8 frac (ptrWithRSW next rsw) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr base (vpnIdx vpn (lvl+1))) 8 frac (ptrWithRSW next rsw) -∗
        swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum next lvl false u) Φ)
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum base (lvl+1) false u) Φ := by
  iintro ⟨HmConf, Htok, Hb, HΦ⟩
  have hnlp : pte_is_non_leaf (Mk_PTE_Flags ptrFlags) = true := nonLeaf_ptr
  -- Keep the recursive call separate from the pointer being read.
  have hstep := m.pt_walk_eq vpn acc .Supervisor mxr do_sum next lvl false u
  have pos : (lvl + 1 >b 0) = true := by simp
  have pred : ((↑(lvl + 1) : Int) - 1).toNat = lvl := by omega
  rw [← m.pt_walk_eq vpn acc .Supervisor mxr do_sum base]
  erw [Functions.pt_walk]
  cases m
  all_goals
    simp only [PagingMode.width, Nat.reduceAdd] at hstep ⊢
    simp only [Functions.pagesize_bits, translate_PTE_addr]
    reduce_closed_widths
    swp_run 40
    reduce_closed_widths
    erw [wpWalkIndex vpn lvl _ (by simp only [Bool.false_and, Bool.false_eq_true, ite_false]; omega),
      pteAddr_add base (vpnIdx vpn (lvl+1))]
    iapply swp_bind
    iapply (swp_read_pte_ctx cpu dq c sie hok _ hptr.1 hptr.2 frac (ptrWithRSW next rsw))
    iframe HmConf Htok Hb
    inext
    iintro HmConf Htok Hb
    simp only [ptrWithRSW_ext, ptrWithRSW_ppn]
    swp_run 40
    simp only [ptrWithRSW_flags]
    swp_run 20
    iapply swp_bind
    iapply (swp_pte_is_invalid_kPtr cpu dq c next)
    iframe HmConf
    iintro HmConf
    swp_run 40
    erw [hstep]
    simp only [pure_bind, escape_ok, bind_pure]
    iapply HΦ $$ HmConf Htok Hb

/-- Read and validate the unique level-zero leaf. -/
theorem PagingMode.swp_pt_walk_leaf_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (b0 : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (dq0 : DFrac) (h0 : pteAddrOk (pteAddr b0 (vpnIdx vpn 0)))
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr b0 (vpnIdx vpn 0)) 8 dq0 (kLeaf ppn perm a d) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr b0 (vpnIdx vpn 0)) 8 dq0 (kLeaf ppn perm a d) -∗
        Φ (.Ok (m.kptWalkOut ppn (kLeaf ppn perm a d) (pteAddr b0 (vpnIdx vpn 0)), u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum b0 0 false u) Φ := by
  iintro ⟨HmConf, Htok, H0, HΦ⟩
  unfold PagingMode.pt_walk
  erw [Functions.pt_walk]
  cases m
  all_goals
    simp only [PagingMode.width, Nat.reduceAdd]
    simp only [Functions.pagesize_bits, translate_PTE_addr]
    reduce_closed_widths
    swp_run 40
    reduce_closed_widths
    erw [pteAddr_add b0 (vpnIdx vpn 0)]
    iapply swp_bind
    iapply (swp_read_pte_ctx cpu dq c sie hok (pteAddr b0 (vpnIdx vpn 0)) h0.1 h0.2 dq0 (kLeaf ppn perm a d))
    iframe HmConf Htok H0
    inext
    iintro HmConf Htok H0
    have hnl : pte_is_non_leaf (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d))) = false := by
      rw [flags_of_kLeaf']; exact nonLeaf_kLeaf perm a d
    have hG : _get_PTE_Flags_G (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d))) = 0#1 := by
      rw [flags_of_kLeaf']; exact (kLeaf_flag_bits perm a d).2.2.1
    sail_norm
    try simp only [ext_of_kLeaf, ppn_of_kLeaf]
    swp_run 40
    try simp only [ext_of_kLeaf, ppn_of_kLeaf]
    swp_run 20
    iapply swp_bind
    iapply (swp_pte_is_invalid_kLeaf cpu dq c ppn perm a d)
    iframe HmConf
    iintro HmConf
    swp_run 40
    iapply swp_bind
    iapply (swp_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum ppn perm a d hperm)
    conf_cases HmConf
    swp_run 40
    conf_intro HmConf
    have hp : BitVec.setWidth 44 (BitVec.setWidth 45 ppn) = ppn := by
      rw [BitVec.setWidth_setWidth_of_le ppn (by decide), BitVec.setWidth_eq]
    have hb : page_based_mem_type_forwards (_get_PTE_Ext_PBMT 0#10) = pure .PBMT_PMA := rfl
    simp only [hp, hb]
    by_cases h : (BitVec.extractLsb' 62 1 c.menvcfg == 0#1) = true
    all_goals
      simp only [h, ↓reduceIte]
      swp_run 10
      unfold PagingMode.kptWalkOut
      iapply HΦ $$ HmConf Htok H0

/-- One path to a 4 KiB mapping. Only levels from zero to the selected
root are inspected. Pointer ownership may be fractional at every level. -/
structure OwnedPath where
  base : Nat → BitVec 44
  frac : Nat → DFrac
  /-- Software bits indexed by the level of the pointer word. -/
  rsw : Nat → BitVec 2 := fun _ => 0

abbrev OwnedPath.addr {n : Nat} (p : OwnedPath) (vpn : BitVec n) (level : Nat) : BitVec 64 :=
  pteAddr (p.base level) (vpnIdx vpn level)

def OwnedPath.valid {n : Nat} (p : OwnedPath) (vpn : BitVec n) (level : Nat) : Prop :=
  ∀ i, i ≤ level → pteAddrOk (p.addr vpn i)

/-- Pointer words only. The level-zero leaf is separate because hardware
may need to write back its A/D bits. -/
def OwnedPath.ptrs [CurCtx] {n : Nat} (p : OwnedPath) (vpn : BitVec n) : Nat → IProp GF
  | 0 => iprop(emp)
  | i+1 => iprop(bytesPointsTo (p.addr vpn (i+1)) 8 (p.frac (i+1)) (ptrWithRSW (p.base i) (p.rsw (i+1))) ∗ p.ptrs vpn i)

/-- The owned walk works from every level, in particular from the mode's root. -/
theorem PagingMode.swp_pt_walk_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (p : OwnedPath) (vpn : BitVec m.vpnBits) (lvl : Nat) (haddr : p.valid vpn lvl)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (dq0 : DFrac)
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrs vpn lvl ∗
    bytesPointsTo (p.addr vpn 0) 8 dq0 (kLeaf ppn perm a d) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrs vpn lvl -∗
        bytesPointsTo (p.addr vpn 0) 8 dq0 (kLeaf ppn perm a d) -∗
        Φ (.Ok (m.kptWalkOut ppn (kLeaf ppn perm a d) (p.addr vpn 0), u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum (p.base lvl) lvl false u) Φ := by
  induction lvl with
  | zero =>
    iintro ⟨Hc, Ht, Hp, Hl, HΦ⟩
    iapply (m.swp_pt_walk_leaf_own cpu dq c sie hok (p.base 0) vpn acc hacc mxr do_sum ppn perm a d
      hperm u dq0 (haddr 0 (by omega)))
    iframe Hc Ht Hl
    inext
    iintro Hc Ht Hl
    iapply HΦ $$ Hc Ht Hp Hl
  | succ i ih =>
    simp only [OwnedPath.ptrs]
    iintro ⟨Hc, Ht, ⟨Hb, Hp⟩, Hl, HΦ⟩
    iapply (m.swp_pt_walk_ptr_own cpu dq c sie hok (p.base (i+1)) (p.base i) vpn i acc mxr do_sum u
      (p.frac (i+1)) (p.rsw (i+1)) (haddr _ (by omega)))
    iframe Hc Ht Hb
    inext
    iintro Hc Ht Hb
    iapply (ih (fun j hj => haddr j (by omega)))
    iframe Hc Ht Hp Hl
    inext
    iintro Hc Ht Hp Hl
    iapply HΦ $$ Hc Ht [Hb Hp] Hl
    iframe Hb Hp

/-- The Sv39 interface names the three page bases and the two fractions directly. -/
private def OwnedPath.sv39 (root b1 b0 : BitVec 44) (dq2 dq1 : DFrac) : OwnedPath :=
  ⟨(fun | 0 => b0 | 1 => b1 | _ => root), (fun | 1 => dq1 | _ => dq2), fun _ => 0⟩

private theorem OwnedPath.valid_sv39 {root b1 b0 : BitVec 44} {vpn : BitVec 27} (dq2 dq1 : DFrac)
    (h2 : pteAddrOk (pteAddr root (vpnIdx vpn 2))) (h1 : pteAddrOk (pteAddr b1 (vpnIdx vpn 1)))
    (h0 : pteAddrOk (pteAddr b0 (vpnIdx vpn 0))) :
    (OwnedPath.sv39 root b1 b0 dq2 dq1).valid vpn 2 := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem swp_pt_walk_own [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (root b1 b0 : BitVec 44) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (dq2 dq1 dq0 : DFrac)
    (h2 : pteAddrOk (pteAddr root (vpnIdx vpn 2))) (h1 : pteAddrOk (pteAddr b1 (vpnIdx vpn 1)))
    (h0 : pteAddrOk (pteAddr b0 (vpnIdx vpn 0)))
    (Φ : Result (PTW_Output 39 × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr root (vpnIdx vpn 2)) 8 dq2 (kPtr b1) ∗
    bytesPointsTo (pteAddr b1 (vpnIdx vpn 1)) 8 dq1 (kPtr b0) ∗
    bytesPointsTo (pteAddr b0 (vpnIdx vpn 0)) 8 dq0 (kLeaf ppn perm a d) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr root (vpnIdx vpn 2)) 8 dq2 (kPtr b1) -∗
        bytesPointsTo (pteAddr b1 (vpnIdx vpn 1)) 8 dq1 (kPtr b0) -∗
        bytesPointsTo (pteAddr b0 (vpnIdx vpn 0)) 8 dq0 (kLeaf ppn perm a d) -∗
        Φ (.Ok (kptWalkOut ppn (kLeaf ppn perm a d) (pteAddr b0 (vpnIdx vpn 0)), u)))
    ⊢ swp cpu (pt_walk39 vpn acc Privilege.Supervisor mxr do_sum root 2 false u) Φ := by
  iintro ⟨HmConf, Htok, H2, H1, H0, HΦ⟩
  have hw := PagingMode.swp_pt_walk_own .sv39 cpu dq c sie hok (OwnedPath.sv39 root b1 b0 dq2 dq1)
    vpn 2 (OwnedPath.valid_sv39 dq2 dq1 h2 h1 h0) acc hacc mxr do_sum ppn perm a d hperm u dq0 Φ
  simp only [OwnedPath.ptrs, OwnedPath.addr, OwnedPath.sv39, ptrWithRSW_zero] at hw
  iapply hw
  iframe HmConf Htok H2 H1 H0
  inext
  iintro HmConf Htok ⟨H2, H1, -⟩ H0
  iapply HΦ $$ HmConf Htok H2 H1 H0

/-- What an `A`/`D` write-back can do to an owned leaf `kLeaf ppn perm a d`:
nothing (`none`, the leaf as it was), or the leaf rewritten to the variant it
reports. -/
def pteUpd (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (p : Option (BitVec 64)) (a' d' : BitVec 1) : Prop :=
  (p = none ∧ a' = a ∧ d' = d) ∨ p = some (kLeaf ppn perm a' d')

/-- In S-stage, ADUE enables hardware A/D updates. -/
theorem swp_hw_updates_pte_own (cpu : CPU) (dq : DFrac) (c : MConf)
    (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1) (Φ : Bool → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ▷ (confCells cpu dq Privilege.Supervisor c -∗ Φ true)
    ⊢ swp cpu (hw_updates_pte .S_Stage) Φ := by
  iintro ⟨HmConf, HΦ⟩
  conf_cases HmConf
  swp_run 60
  conf_intro HmConf
  iapply HΦ $$ HmConf

/-- **A/D update on an owned leaf**. A walk supplies the exact expected word.
V2 checks write permissions and compares this word atomically. The usable
TLB-hit path below needs no comparison and writes no bytes. -/
theorem swp_update_and_write_pte_own [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (addr : BitVec 64) (haddr : pteAddrOk addr) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (u : Unit) (Φ : Result (Option (BitVec 64)) PTW_Error → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo addr 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        ∀ (p : Option (BitVec 64)) (a' d' : BitVec 1), ⌜pteUpd ppn perm a d p a' d'⌝ -∗
        bytesPointsTo addr 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗ Φ (.Ok p))
    ⊢ swp cpu (update_and_write_pte (.Physaddr addr) 8 (kLeaf ppn perm a d) acc .S_Stage u) Φ := by
  iintro ⟨HmConf, Htok, Hb, HΦ⟩
  have hpl := kernelAccess_plain acc hacc
  have hupd := update_PTE_Bits_pteSetAD (mkPte ppn perm.flags) a d acc hpl
  unfold update_and_write_pte
  change update_PTE_Bits (kLeaf ppn perm a d) acc .S_Stage = _ at hupd
  rw [hupd]
  split
  · sail_norm
    iapply swp_bind
    iapply (swp_hw_updates_pte_own cpu dq c hadue)
    iframe HmConf
    inext
    iintro HmConf
    sail_norm
    rw [← kLeaf]
    iapply (swp_cas_pte_ctx cpu dq c sie hok addr haddr.1 haddr.2 (kLeaf ppn perm a d)
      (kLeaf ppn perm 1#1 (if (d == 0#1) && accWrites acc then 1#1 else d)))
    iframe HmConf Htok Hb
    inext
    iintro HmConf Htok Hb
    iapply HΦ $$ HmConf Htok %_ %_ %_ [] Hb
    ipureintro; exact Or.inr rfl
  · swp_run 20
    iapply HΦ $$ HmConf Htok %none %a %d [] Hb
    ipureintro; exact Or.inl ⟨rfl, rfl, rfl⟩

/-- The TLB after a translation of `vpn` over an owned leaf now at
`kLeaf ppn perm a d` at `addr`: unchanged, or the page's slot caching that
leaf. -/
def tlbAfter {n : Nat} (tlb tlb' : Tlb) (vpn : BitVec n) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (addr : BitVec 64) : Prop :=
  tlb' = tlb ∨ tlb' = vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr))

/-- **A usable TLB hit on an entry caching an owned leaf**. The cached
word passes the permission check and needs no A/D update. -/
theorem PagingMode.swp_translate_TLB_hit_own (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (_hok : SConfPhys (GF := GF) c sie) (_hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (i : Nat) (ent : TLB_Entry) (hi : i = tlbHash vpn) (hget : tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent)
    (addr : BitVec 64) (_haddr : pteAddrOk addr) (ppn : BitVec 44) (perm : KPerm) (ac dc a d : BitVec 1)
    (hent : ent = tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm ac dc) addr)
    (huse : update_PTE_Bits (kLeaf ppn perm ac dc) acc .S_Stage = pure none)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo addr 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        ∀ (a' d' : BitVec 1), bytesPointsTo addr 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜tlbAfter tlb tlb' vpn ppn perm a' d' addr⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc Privilege.Supervisor mxr do_sum u i ent) Φ := by
  iintro ⟨HmConf, Htok, Hb, Htlb, HΦ⟩
  subst hent hi
  iapply (m.swp_translate_TLB_cached cpu dq c vpn acc hacc mxr do_sum _ addr ppn perm ac dc hperm huse u)
  iframe HmConf
  iintro HmConf
  iapply HΦ $$ HmConf Htok %a %d Hb %tlb Htlb
  ipureintro; exact Or.inl rfl

abbrev swp_translate_TLB_hit_own [CurCtx] := PagingMode.sv39.swp_translate_TLB_hit_own (GF := GF)

/-- On a miss the walker reads all levels, conditionally updates the
level-zero word and caches the resulting PTE in this VPN's slot. -/
theorem PagingMode.swp_translate_TLB_miss_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (tlb : Tlb) (p : OwnedPath) (vpn : BitVec m.vpnBits) (haddr : p.valid vpn m.rootLevel)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrs vpn m.rootLevel ∗
    bytesPointsTo (p.addr vpn 0) 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrs vpn m.rootLevel -∗
        ∀ (a' d' : BitVec 1), bytesPointsTo (p.addr vpn 0) 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜tlbAfter tlb tlb' vpn ppn perm a' d' (p.addr vpn 0)⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 (p.base m.rootLevel) vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  have walkEq := m.pt_walk_eq
  have rootEq := m.get_root_level_eq
  have addEq := m.add_to_TLB_eq
  have hwalk := m.swp_pt_walk_own cpu dq c sie hok p vpn m.rootLevel haddr acc hacc mxr do_sum
    ppn perm a d hperm u (DFrac.own 1)
  have hadd := m.swp_add_to_TLB_kpt (GF := GF) cpu tlb vpn ppn
  cases m
  all_goals
    simp only [PagingMode.width, PagingMode.vpnBits, Nat.reduceAdd, Nat.reduceSub] at walkEq rootEq addEq hwalk
    iintro ⟨HmConf, Htok, Hp, H0, Htlb, HΦ⟩
    unfold PagingMode.translate_TLB_miss Functions.translate_TLB_miss
    simp only [PagingMode.width, Nat.reduceAdd]
    reduce_closed_widths
    swp_run 20
    erw [walkEq, rootEq]
    iapply swp_bind
    iapply hwalk
    iframe HmConf Htok Hp H0
    inext
    iintro HmConf Htok Hp H0
    unfold PagingMode.kptWalkOut
    swp_run 20
    iapply swp_bind
    iapply (swp_update_and_write_pte_own cpu dq c sie hok hadue acc hacc _ (haddr 0 (Nat.zero_le _)) ppn perm a d u)
    iframe HmConf Htok H0
    iintro HmConf Htok %pte %a' %d' %hp H0
    rcases hp with ⟨rfl, rfl, rfl⟩ | rfl
    all_goals
      swp_run 20
      erw [addEq]
      iapply swp_bind
      iapply (hadd (kLeaf ppn perm a' d') _)
      iframe Htlb
      inext
      iintro Htlb
      swp_run 20
      iapply HΦ $$ HmConf Htok Hp %a' %d' H0 %_ Htlb
      ipureintro; exact Or.inr rfl

theorem swp_translate_TLB_miss_own [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (tlb : Tlb) (root b1 b0 : BitVec 44) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (dq2 dq1 : DFrac)
    (h2 : pteAddrOk (pteAddr root (vpnIdx vpn 2))) (h1 : pteAddrOk (pteAddr b1 (vpnIdx vpn 1)))
    (h0 : pteAddrOk (pteAddr b0 (vpnIdx vpn 0)))
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr root (vpnIdx vpn 2)) 8 dq2 (kPtr b1) ∗
    bytesPointsTo (pteAddr b1 (vpnIdx vpn 1)) 8 dq1 (kPtr b0) ∗
    bytesPointsTo (pteAddr b0 (vpnIdx vpn 0)) 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr root (vpnIdx vpn 2)) 8 dq2 (kPtr b1) -∗
        bytesPointsTo (pteAddr b1 (vpnIdx vpn 1)) 8 dq1 (kPtr b0) -∗
        ∀ (a' d' : BitVec 1), bytesPointsTo (pteAddr b0 (vpnIdx vpn 0)) 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜tlbAfter tlb tlb' vpn ppn perm a' d' (pteAddr b0 (vpnIdx vpn 0))⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_miss39 0#16 root vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, Htok, H2, H1, H0, Htlb, HΦ⟩
  have hw := PagingMode.swp_translate_TLB_miss_own .sv39 cpu dq c sie hok hadue tlb
    (OwnedPath.sv39 root b1 b0 dq2 dq1) vpn (OwnedPath.valid_sv39 dq2 dq1 h2 h1 h0)
    acc hacc mxr do_sum ppn perm a d hperm u Φ
  simp only [PagingMode.rootLevel, OwnedPath.ptrs, OwnedPath.addr, OwnedPath.sv39, ptrWithRSW_zero] at hw
  iapply hw
  iframe HmConf Htok H2 H1 H0 Htlb
  iintro HmConf Htok ⟨H2, H1, -⟩ %a' %d' H0 %tlb' Htlb %htlb'
  iapply HΦ $$ HmConf Htok H2 H1 %a' %d' H0 %tlb' Htlb
  ipureintro; exact htlb'

/-- The resident entry of `vpn`'s slot, when it matches the page, caches the
owned leaf at `addr` (the TLB premise of an owned-table translation). -/
def tlbVpnOk {n : Nat} (tlb : Tlb) (vpn : BitVec n) (ppn : BitVec 44) (perm : KPerm) (addr : BitVec 64) : Prop :=
  ∀ ent, tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent →
    match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true →
    ∃ ac dc : BitVec 1, ent = tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm ac dc) addr

/-- The TLB hit and the walk share the same owned path. A hit requiring
an A/D update is re-walked, with full write permission on the leaf only. -/
theorem PagingMode.swp_translateAddr_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (p : OwnedPath)
    (hok : m.SConfKpt (GF := GF) c (p.base m.rootLevel) sie) (tlb : Tlb) (va : BitVec 64)
    (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true)
    (haddr : p.valid (m.vpnOf va) m.rootLevel)
    (htlb : tlbVpnOk tlb (m.vpnOf va) ppn perm (p.addr (m.vpnOf va) 0))
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrs (m.vpnOf va) m.rootLevel ∗
    bytesPointsTo (p.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrs (m.vpnOf va) m.rootLevel -∗
        ∀ (a' d' : BitVec 1),
        bytesPointsTo (p.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜tlbAfter tlb tlb' (m.vpnOf va) ppn perm a' d' (p.addr (m.vpnOf va) 0)⌝ -∗
        Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64 (ppn ++ BitVec.extractLsb' 0 12 va)),
          page_based_mem_type.PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  let R : IProp GF := iprop% ctxTok cpu curCtx ∗ p.ptrs (m.vpnOf va) m.rootLevel ∗
    bytesPointsTo (p.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (kLeaf ppn perm a d)
  let Q : IProp GF := iprop% ctxTok cpu curCtx ∗ p.ptrs (m.vpnOf va) m.rootLevel ∗
    ∃ a' d' tlb', bytesPointsTo (p.addr (m.vpnOf va) 0) 8 (DFrac.own 1) (kLeaf ppn perm a' d') ∗
      Register.tlb ↦ᵣ[cpu] tlb' ∗ ⌜tlbAfter tlb tlb' (m.vpnOf va) ppn perm a' d' (p.addr (m.vpnOf va) 0)⌝
  refine Entails.trans ?_ (m.swp_translateAddr_via cpu dq c sie (p.base m.rootLevel) hok tlb va hcanon acc
    hacc ppn R Q ?_ ?_ Φ)
  · unfold R Q
    iintro ⟨Hc, Ht, Hp, H0, Htlb, HΦ⟩
    iframe Hc Ht Hp H0 Htlb
    iintro Hc ⟨Ht, Hp, %a', %d', %tlb', H0, Htlb, %htlb'⟩
    iapply HΦ $$ Hc Ht Hp %a' %d' H0 %tlb' Htlb %htlb'
  · intro mxr do_sum i ent hhit huse Ψ
    obtain ⟨hi, hget, hm⟩ := hhit
    obtain ⟨ac, dc, hent⟩ := htlb ent hget hm
    rw [hent, tlb_get_pte_tlbEntryOf] at huse
    unfold R Q
    iintro ⟨Hc, Htlb, ⟨Ht, Hp, H0⟩, HΨ⟩
    iapply (m.swp_translate_TLB_hit_own cpu dq c sie hok.1 hok.2.2.2.2 tlb (m.vpnOf va) acc hacc
      mxr do_sum i ent hi hget _ (haddr 0 (Nat.zero_le _)) ppn perm ac dc a d hent huse hperm ())
    iframe Hc Ht H0 Htlb
    iintro Hc Ht %a' %d' H0 %tlb' Htlb %htlb'
    iapply HΨ $$ Hc [Ht Hp H0 Htlb]
    iframe Ht Hp
    iexists a', d', tlb'
    iframe H0 Htlb
    ipureintro; exact htlb'
  · intro mxr do_sum Ψ
    unfold R Q
    iintro ⟨Hc, Htlb, ⟨Ht, Hp, H0⟩, HΨ⟩
    iapply (m.swp_translate_TLB_miss_own cpu dq c sie hok.1 hok.2.2.2.2 tlb p (m.vpnOf va) haddr acc
      hacc mxr do_sum ppn perm a d hperm ())
    iframe Hc Ht Hp H0 Htlb
    iintro Hc Ht Hp %a' %d' H0 %tlb' Htlb %htlb'
    iapply HΨ $$ Hc [Ht Hp H0 Htlb]
    iframe Ht Hp
    iexists a', d', tlb'
    iframe H0 Htlb
    ipureintro; exact htlb'

theorem swp_translateAddr_own [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : SConfKpt (GF := GF) c root sie) (b1 b0 : BitVec 44) (tlb : Tlb) (va : BitVec 64)
    (hcanon : BitVec.signExtend 64 (BitVec.extractLsb' 0 39 va) = va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (dq2 dq1 : DFrac)
    (h2 : pteAddrOk (pteAddr root (vpnIdx (vpnOf va) 2))) (h1 : pteAddrOk (pteAddr b1 (vpnIdx (vpnOf va) 1)))
    (h0 : pteAddrOk (pteAddr b0 (vpnIdx (vpnOf va) 0)))
    (htlb : tlbVpnOk tlb (vpnOf va) ppn perm (pteAddr b0 (vpnIdx (vpnOf va) 0)))
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr root (vpnIdx (vpnOf va) 2)) 8 dq2 (kPtr b1) ∗
    bytesPointsTo (pteAddr b1 (vpnIdx (vpnOf va) 1)) 8 dq1 (kPtr b0) ∗
    bytesPointsTo (pteAddr b0 (vpnIdx (vpnOf va) 0)) 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr root (vpnIdx (vpnOf va) 2)) 8 dq2 (kPtr b1) -∗
        bytesPointsTo (pteAddr b1 (vpnIdx (vpnOf va) 1)) 8 dq1 (kPtr b0) -∗
        ∀ (a' d' : BitVec 1),
        bytesPointsTo (pteAddr b0 (vpnIdx (vpnOf va) 0)) 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜tlbAfter tlb tlb' (vpnOf va) ppn perm a' d' (pteAddr b0 (vpnIdx (vpnOf va) 0))⌝ -∗
        Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64 (ppn ++ BitVec.extractLsb' 0 12 va)),
          page_based_mem_type.PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  iintro ⟨HmConf, Htok, H2, H1, H0, Htlb, HΦ⟩
  have hw := PagingMode.swp_translateAddr_own .sv39 cpu dq c sie
    (OwnedPath.sv39 root b1 b0 dq2 dq1) hok tlb va hcanon acc hacc ppn perm a d hperm
    (OwnedPath.valid_sv39 dq2 dq1 h2 h1 h0) htlb Φ
  rw [show PagingMode.sv39.vpnOf va = vpnOf va from rfl] at hw
  simp only [PagingMode.rootLevel, OwnedPath.ptrs, OwnedPath.addr, OwnedPath.sv39, ptrWithRSW_zero] at hw
  iapply hw
  iframe HmConf Htok H2 H1 H0 Htlb
  iintro HmConf Htok ⟨H2, H1, -⟩ %a' %d' H0 %tlb' Htlb %htlb'
  iapply HΦ $$ HmConf Htok H2 H1 %a' %d' H0 %tlb' Htlb %htlb'

/-- The TLB after a translation of `vpn` that cached (or refreshed) a leaf
`kLeaf ppn perm _ _` at `addr`, the bits unknown. -/
def tlbAfterE {n : Nat} (tlb tlb' : Tlb) (vpn : BitVec n) (ppn : BitVec 44) (perm : KPerm) (addr : BitVec 64) : Prop :=
  tlb' = tlb ∨ ∃ a d : BitVec 1,
    tlb' = vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr))

theorem tlbAfter.E {n : Nat} {tlb tlb' : Tlb} {vpn : BitVec n} {ppn : BitVec 44} {perm : KPerm} {a d : BitVec 1}
    {addr : BitVec 64} (h : tlbAfter tlb tlb' vpn ppn perm a d addr) : tlbAfterE tlb tlb' vpn ppn perm addr := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a, d, h⟩

end MachCSL
