import MachCSL.PteAtomic
import MachCSL.Wp
import MachCSL.SailMemory

/-! A lifting rule for the V2 PTE update when the caller owns the entry.
The ownership premise pins the entire expected word at the top of memory.
Reservation conflicts may still block the step. -/
namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Iris.Std Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D

variable {hlc : HasLC} {GF : BundledGFunctors}

theorem topBytes_of_read_at_top (σ : MState) (cpu : CPU) (pa : PAddr)
    (n : Nat) (w : BitVec (8 * n)) (ok : mmOk σ)
    (rd : σ.mem.readBytes (hartAgent cpu) σ.top pa n w) : σ.mem.topBytes pa n w := by
  intro j hj
  have h := rd j hj
  unfold FlatMem.read at h
  cases he : σ.mem[pa + BitVec.ofNat 64 j]? with
  | none => rw [he] at h; exact h
  | some H =>
    rw [he] at h
    cases H with
    | nil => exact h
    | cons e es =>
      have vis := histOk_top_visible _ _ e (ok.1 _ _ he) (by simp) (hartAgent cpu)
      change Hist.read (hartAgent cpu) σ.top (e :: es) = _ at h
      rw [Hist.read_cons_visible _ _ _ _ vis] at h
      exact h

/-- The ghost store already records the new bytes and their author. Bring
the AMO snapshot map and pending acquire bit into sync with the implicit
update. Hardware LR sets are tracked separately in the machine. -/
theorem sync_pte_reservation [MachFixedGS hlc GF] (E : EraGS)
    (σ : MState) (cpu : CPU) (pa : PAddr) (n : Nat) (w : BitVec (8*n))
    (ok : mmOk (σ.publishPte cpu pa n w)) :
    memModelAt E (σ.store cpu pa n w false) ∗ resvFragAt E cpu none false ⊢@{IProp GF}
      |==> (memModelAt E (σ.publishPte cpu pa n w) ∗
        resvFragAt E cpu ((σ.publishPte cpu pa n w).resv cpu) (σ.hr cpu).acq) := by
  unfold memModelAt resvFragAt
  iintro ⟨⟨Htop, Hauth, Hviews, Hresv, _⟩, Hfrag⟩
  imod ghost_map_update (((σ.publishPte cpu pa n w).resv cpu, (σ.hr cpu).acq) : ResvVal)
      $$ Hresv Hfrag with ⟨Hresv, Hfrag⟩
  imodintro
  have hr : resvMap (σ.publishPte cpu pa n w) =
      Iris.Std.PartialMap.insert (resvMap (σ.store cpu pa n w false)) cpu.val
        ((σ.publishPte cpu pa n w).resv cpu, (σ.hr cpu).acq) := by
    apply resvMap_upd _ _ cpu _ _ ⟨rfl, rfl⟩
    intro c hc
    simp only [MState.publishPte]
    split <;> simp
  rw [hr]
  iframe Hresv Hfrag
  have view (c : CPU) : hartViewsAt (GF := GF) E (σ.publishPte cpu pa n w) c =
      hartViewsAt E (σ.store cpu pa n w false) c :=
    (hartViews_store_plain E σ cpu pa n w c).symm
  rw [BigSepL.bigSepL_eq (fun {_ c} _ => view c)]
  rw [show (σ.publishPte cpu pa n w).top = (σ.store cpu pa n w false).top from rfl,
      show (σ.publishPte cpu pa n w).log = (σ.store cpu pa n w false).log from rfl]
  iframe Htop Hauth Hviews
  ipureintro
  exact ok

variable [MachGS hlc GF]

/-- A full-width compare-and-update of an exclusively owned Sv39 entry.
The operation keeps the guest's unrelated LR/SC state. -/
theorem swp_pte_cas_owned (cpu : CPU) (pa : PAddr) (ξ : CtxId)
    (old new : BitVec 64) (aligned : pa.toNat % 8 = 0) (Φ : Except Unit Unit → IProp GF) :
    ctxTok cpu ξ ∗ ctxBytes ξ pa 8 (DFrac.own 1) old ∗
    ▷ (ctxTok cpu ξ -∗ ctxBytes ξ pa 8 (DFrac.own 1) new -∗ Φ (.ok ()))
    ⊢ swp cpu (MachCSL.ArchSem.write (.AK_PTE_CAS old) pa 8 new) Φ := by
  unfold swp
  iintro ⟨Htok, Hb, HΦ⟩ %C %hC Hk
  unfold MachCSL.ArchSem.write
  rw [hC]
  iloeb as IH
  iapply wpHart_lift
  iintro %σ Hσ
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  ihave %ok : ⌜mmOk σ⌝ $$ [Hmm]
  · iapply memModel_mmOk $$ Hmm
  ihave %hrd : ⌜∀ t, σ.tv cpu ≤ t → σ.mem.readBytes (hartAgent cpu) t pa 8 old⌝
      $$ [Hmm Htok Hmem Hb]
  · icases ctxTok_cases cpu ξ $$ Htok with ⟨Hctx, _⟩
    iapply ctxBytes_readable σ cpu ξ pa 8 (DFrac.own 1) old $$ [Hmm Hctx Hmem Hb]
    iframe
  have rd := hrd σ.top (ok.2.1 cpu).1
  have ram := ramBytes_of_readBytes ok.2.2.2.1 rd
  have top := topBytes_of_read_at_top σ cpu pa 8 old ok rd
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplit
  · ipureintro
    refine ⟨rfl, ?_⟩
    by_cases hno : othersReserve σ.resv cpu pa 8
    · exact ⟨_, σ, Or.inr (Or.inl ⟨⟨hno, rfl⟩, rfl⟩)⟩
    · exact ⟨_, _, Or.inr (Or.inr ⟨old, rfl, rfl, Or.inr rfl, aligned, ram, hno,
        Or.inl ⟨by change σ.mem.topBytes pa 8 (BitVec.ofNat 64 old.toNat); simpa using top, rfl, rfl⟩⟩)⟩
  inext
  iintro %m' %σ' %step _
  rcases step with ⟨_, _, _, ⟨⟨_, impossible⟩, _⟩, _⟩ | ⟨⟨_, same⟩, rfl⟩ |
      ⟨expected, equal, _, _, _, _, hno, outcome⟩
  · cases impossible
  · subst σ'
    imod Hmask
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %σ %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply IH $$ Htok Hb [HΦ] Hk
      inext
      iexact HΦ
  · have he : old = expected := Option.some.inj equal
    subst expected
    obtain ⟨_, rfl, rfl⟩ := outcome.resolve_right (fun bad => bad.1 (by change σ.mem.topBytes pa 8 (BitVec.ofNat 64 old.toNat); simpa using top))
    icases ctxTok_cases cpu ξ $$ Htok with ⟨Hctx, %r, Hfrag⟩
    imod ctx_store σ cpu ξ pa 8 new r ram hno $$ [$Hmm $Hctx $Hfrag] with ⟨Hmm, Hctx, Hfrag, #Hkey⟩
    imod sync_pte_reservation _ σ cpu pa 8 new (mmOk_publishPte _ _ _ _ _ ram hno ok)
        $$ [$Hmm $Hfrag] with ⟨Hmm, Hfrag⟩
    imod ctxBytes_update ξ σ.mem pa 8 old new (σ.top + 1) (hartAgent cpu) $$ [$Hkey $Hmem $Hb]
      with ⟨Hmem, Hb⟩
    imod Hmask
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · isimp only [MachCSL.ArchSem.request]
      ispecialize Hclose $$ %(σ.publishPte cpu pa 8 new) %⟨fun _ _ => rfl, rfl⟩
      isimp only [show (σ.publishPte cpu pa 8 new).regs = σ.regs from rfl,
        show (σ.publishPte cpu pa 8 new).mem =
          σ.mem.writeBytes pa 8 new (σ.top + 1) (hartAgent cpu) from rfl] at Hclose
      iapply Hclose $$ Hregs Hmem Hmm
    · iapply Hk
      iapply HΦ $$ [Hctx Hfrag] Hb
      iapply ctxTok_introB cpu ξ _ _
      iframe Hctx Hfrag

open LeanRV64D.Functions

/-- Connect the generated S-stage helper to the checked event. A failed
physical check never emits a write. Successful checks hand the eight bytes
to the CAS rule only after PMP and PMA have granted the access. -/
theorem swp_cas_pte_owned (cpu : CPU) (pa : PAddr) (ξ : CtxId)
    (old new : BitVec 64) (aligned : pa.toNat % 8 = 0)
    (Φ : Result (Option (BitVec 64)) PTW_Error → IProp GF) :
    swp cpu (phys_access_check (.Store .PageTableEntry) .PBMT_PMA .Supervisor (.Physaddr pa) 8 false)
      (fun r => match r with
        | .Err _ => Φ (.Err (.PTW_No_Access ()))
        | .Ok _ => iprop(ctxTok cpu ξ ∗ ctxBytes ξ pa 8 (DFrac.own 1) old ∗
            ▷ (ctxTok cpu ξ -∗ ctxBytes ξ pa 8 (DFrac.own 1) new -∗ Φ (.Ok (some new)))))
    ⊢ swp cpu (cas_pte (.Physaddr pa) 8 old new) Φ := by
  iintro Hcheck
  unfold cas_pte
  iapply swp_bind
  iapply swp_mono
  iframe Hcheck
  iintro %r H
  cases r with
  | Err _ =>
    isimp only []
    iapply swp_ret
    iexact H
  | Ok _ =>
    have ze : zero_extend (m := 64) old = old := by
      unfold zero_extend Sail.BitVec.zeroExtend
      simp
    isimp only [ze, bits_of_physaddr]
    rw [sail_write_event, bind_assoc]
    have hw : BitVec.setWidth (8 * 8) new = new := by simp
    isimp only [hw, write_bytes_8]
    iapply swp_bind
    iapply swp_pte_cas_owned cpu pa ξ old new aligned
    icases H with ⟨Htok, Hb, HΦ⟩
    iframe Htok Hb
    inext
    iintro Htok Hb
    isimp only [pure_bind]
    iapply swp_ret
    iapply HΦ $$ Htok Hb

end MachCSL
