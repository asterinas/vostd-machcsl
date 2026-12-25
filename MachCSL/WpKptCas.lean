import MachCSL.WpKptTlb
import MachCSL.WpPteAtomic

/-! The shared table can change between a leaf read and its implicit
store. Open the invariant only for the actual compare-and-update step. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem PagingMode.swpRetry_pte_cas (m : PagingMode) [CurCtx] (cpu : CPU) (pa basis : BitVec 64)
    (t : PTree) (M : RegMapF (BitVec 64)) (hmem : (pa, basis) ∈ t.entries m.rootLevel)
    (old new : BitVec 64) (aligned : pa.toNat % 8 = 0) (hn : pteVariant basis new)
    (r : Option Resv) (R : IProp GF) (Φ : Except Unit Unit → IProp GF) :
    m.kptOn t M ∗ resvFragAny cpu r ∗
    ▷ ((∀ r', resvFragAny cpu r' -∗ Φ (.ok ())) ∧ (resvFragAny cpu r -∗ R))
    ⊢ swpRetry cpu pa R (MachCSL.ArchSem.write (.AK_PTE_CAS old) pa 8 new) Φ := by
  unfold PagingMode.kptOn swpRetry
  iintro ⟨⟨-, -, -, %fl, #Hinv, -⟩, Hfrag, HΦ⟩ %C %resume %hc HK
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
  unfold MachCSL.ArchSem.write
  rw [hc]
  iloeb as IH
  iapply wpHartAt_lift
  iintro %σ %hp Hσ
  by_cases hno : othersReserve σ.resv cpu pa 8
  · iapply fupd_mask_intro LawfulSet.empty_subset
    iintro Hmask
    isplit
    · ipureintro
      exact ⟨rfl, _, σ, Or.inr (Or.inl ⟨⟨hno, rfl⟩, rfl⟩)⟩
    inext
    iintro %m' %σ' %hs _
    rcases hs with ⟨_, _, _, ⟨⟨_, bad⟩, _⟩, _⟩ | ⟨⟨_, rfl⟩, rfl⟩ |
        ⟨_, _, _, _, _, _, free, _⟩
    · cases bad
    · imod Hmask
      imodintro
      iframe Hσ
      rw [hp]
      iapply IH $$ Hfrag [HΦ] HK
      inext
      iexact HΦ
    · exact (free hno).elim
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  ihave %ok : ⌜mmOk σ⌝ $$ [Hmm]
  · iapply memModel_mmOk $$ Hmm
  iinv Hinv with Hbody Hseal
  icases Hbody with >Hbody
  icases m.kptBody_acc t fl i pa basis hi $$ Hbody with ⟨Hcell, Hback⟩
  icases pteCell_cases pa basis (fl i) $$ Hcell with ⟨%v0, %W, Hw, %pin⟩
  icases wordCellT_cases pa 8 (fl i) v0 W $$ Hw with ⟨%Hold, Hb, %htail⟩
  ihave %hget : ⌜histsAt σ.mem pa 8 (W.hist Hold)⌝ $$ [Hmem Hb]
  · iapply histBytes_valid σ.mem pa 8 _ (W.hist Hold) $$ [Hmem Hb]
    iframe
  have ram : ramBytes pa 8 := ramBytes_of_cells ok.2.2.2.1 (fun j hj => ⟨_, hget j hj⟩)
  let k : Except Unit Unit → SailM Unit := fun v => C (FreeM.pure v)
  have hstep := fun m s => hartStep_pte cpu σ s pa 8 old new k m (Or.inr rfl) aligned ram hno
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplit
  · ipureintro
    refine ⟨rfl, ?_⟩
    by_cases h : σ.mem.topBytes pa 8 (BitVec.ofNat (8 * 8) old.toNat)
    · exact ⟨_, _, (hstep _ _).mpr (Or.inl ⟨h, rfl, rfl⟩)⟩
    · exact ⟨resume, σ, (hstep _ _).mpr (Or.inr ⟨h, rfl, _, hp, rfl, rfl, rfl⟩)⟩
  inext
  iintro %m' %σ' %hs _
  rcases (hstep m' σ').mp hs with ⟨_, rfl, rfl⟩ | ⟨_, rfl, point, hpoint, _, _, rfl⟩
  · icases resvFragAny_cases cpu r $$ Hfrag with ⟨%acq, Hfrag⟩
    imod memModel_store_plain _ σ cpu pa 8 new r acq ram hno $$ [$Hmm $Hfrag]
      with ⟨Hmm, Hfrag, _, _⟩
    imod sync_pte_reservation _ σ cpu pa 8 new (mmOk_publishPte _ _ _ _ _ ram hno ok)
      $$ [$Hmm $Hfrag] with ⟨Hmm, Hfrag⟩
    imod histBytes_update σ.mem pa 8 (W.hist Hold) (σ.top + 1) (hartAgent cpu) new
      $$ [$Hmem $Hb] with ⟨Hmem, Hb⟩
    imod Hmask
    ihave Hw := wordCellT_push pa 8 (fl i) v0 W Hold htail (σ.top + 1) (hartAgent cpu) new $$ Hb
    have hpin : pteVariant basis v0 ∧ ∀ e ∈
        (⟨σ.top + 1, hartAgent cpu, new⟩ :: W : WordHist 8), pteVariant basis e.v := by
      refine ⟨pin.1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hn
      · exact pin.2 e he
    ihave Hcell := pteCell_intro pa basis (fl i) v0 _ hpin $$ Hw
    imod Hseal $$ (Hback $$ Hcell)
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · ispecialize Hclose $$ %(σ.publishPte cpu pa 8 new) %⟨fun _ _ => rfl, rfl⟩
      isimp only [show (σ.publishPte cpu pa 8 new).regs = σ.regs from rfl,
        show (σ.publishPte cpu pa 8 new).mem =
          σ.mem.writeBytes pa 8 new (σ.top + 1) (hartAgent cpu) from rfl] at Hclose
      iapply Hclose $$ Hregs Hmem Hmm
    · ihave Hs := BI.and_elim_l $$ HK
      ihave Hdone := BI.and_elim_l $$ HΦ
      ihave Hfrag := resvFragAny_of cpu _ _ $$ Hfrag
      ihave Hwp := Hs $$ %(.ok ()) (Hdone $$ Hfrag)
      unfold wpHart at *
      iapply Hwp
  · obtain rfl := Option.some.inj (hp.symm.trans hpoint)
    imod Hmask
    ihave Hw := wordCellT_intro pa 8 (fl i) v0 W Hold htail $$ Hb
    ihave Hcell := pteCell_intro pa basis (fl i) v0 _ pin $$ Hw
    imod Hseal $$ (Hback $$ Hcell)
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %σ' %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · ihave Hr := BI.and_elim_r $$ HK
      ihave Hretry := BI.and_elim_r $$ HΦ
      ihave Hwp := Hr $$ (Hretry $$ Hfrag)
      unfold wpHart at *
      iapply Hwp

abbrev swpRetry_pte_cas [CurCtx] := PagingMode.sv39.swpRetry_pte_cas (GF := GF)

end MachCSL
