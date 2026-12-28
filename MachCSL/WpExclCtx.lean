import MachCSL.WpAtomic

/-! Exclusive pairs over bytes owned by one execution context. -/
namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-! ## Owned bytes, exclusively -/

/-- The byte histories behind owned bytes: their heads spell the bytes, and
the same histories give the bytes back (the keys are persistent). -/
theorem ctxBytes_hist (ξ : CtxId) (pa : PAddr) (dq : DFrac) (bs : Nat → BitVec 8) : ∀ n : Nat,
    ([∗list] j ∈ List.range n, ctxByte ξ (pa + BitVec.ofNat 64 j) dq (bs j)) ⊢@{IProp GF}
      ∃ Hs : Nat → Hist, ([∗list] j ∈ List.range n, (pa + BitVec.ofNat 64 j) ↦ₕ{dq} Hs j) ∗
        ⌜∀ j, j < n → Hs j ≠ [] ∧ (Hs j).head?.map HEnt.v = some (bs j)⌝ ∗
        (([∗list] j ∈ List.range n, (pa + BitVec.ofNat 64 j) ↦ₕ{dq} Hs j) -∗
          [∗list] j ∈ List.range n, ctxByte ξ (pa + BitVec.ofNat 64 j) dq (bs j))
  | 0 => by
    iintro _
    iexists (fun _ => [])
    isplitl []
    · simp only [List.range_zero, Iris.Algebra.BigOpL.bigOpL_nil]; iempintro
    isplit
    · ipureintro; intro j hj; omega
    · iintro _
      simp only [List.range_zero, Iris.Algebra.BigOpL.bigOpL_nil]; iempintro
  | n + 1 => by
    rw [List.range_succ]
    iintro Hb
    icases BigSepL.bigSepL_snoc.1 $$ Hb with ⟨Hb1, Hb2⟩
    icases ctxBytes_hist ξ pa dq bs n $$ Hb1 with ⟨%Hs1, H1, %h1, W1⟩
    icases ctxByte_cases ξ _ _ _ $$ Hb2 with ⟨%e, %H, Hpt, %he, #Hkey⟩
    have hmem : ∀ {k x : Nat}, (List.range n)[k]? = some x → x ≠ n := by
      intro k x hk hx
      have := List.mem_of_getElem? hk
      rw [List.mem_range] at this
      omega
    iexists (fun j => if j = n then e :: H else Hs1 j)
    have heq : ([∗list] j ∈ List.range n, (pa + BitVec.ofNat 64 j) ↦ₕ{dq}
        (fun j => if j = n then e :: H else Hs1 j) j) =
        ([∗list] j ∈ List.range n, (pa + BitVec.ofNat 64 j) ↦ₕ{dq} Hs1 j : IProp GF) := by
      apply BigSepL.bigSepL_eq
      intro k x hk
      simp only [hmem hk, ite_false]
    isplitl [H1 Hpt]
    · iapply BigSepL.bigSepL_snoc.2
      simp only [ite_true]
      rw [heq]
      iframe H1 Hpt
    isplit
    · ipureintro
      intro j hj
      by_cases hjn : j = n
      · subst hjn; simp [he]
      · simp only [hjn, ite_false]; exact h1 j (by omega)
    · iintro Hh
      icases BigSepL.bigSepL_snoc.1 $$ Hh with ⟨Hh1, Hh2⟩
      simp only [ite_true]
      rw [heq]
      iapply BigSepL.bigSepL_snoc.2
      isplitl [Hh1 W1]
      · iapply W1 $$ Hh1
      · try simp only [List.length_range]
        rw [← he]
        iapply ctxByte_intro ξ _ dq e H $$ [Hh2]
        iframe Hh2 Hkey

/-- **The read half of an exclusive pair, from ownership**: owned bytes
give the accessor directly (no invariant to open); the heads read are the
owned value. -/
theorem ctxBytes_exclReadAU (ξ : CtxId) (pa : PAddr) (n : Nat) (dq : DFrac) (w : BitVec (8 * n)) :
    ctxBytes (GF := GF) ξ pa n dq w ⊢ exclReadAU pa n (fun w0 => iprop(⌜w0 = w⌝ ∗ ctxBytes ξ pa n dq w)) := by
  unfold ctxBytes exclReadAU histBytes
  iintro H
  icases ctxBytes_hist ξ pa dq (nthByte w) n $$ H with ⟨%Hs, Hh, %h, W⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  iexists (fun _ => dq), Hs
  iframe Hh
  isplit
  · ipureintro; exact fun j hj => (h j hj).1
  inext
  iintro %w0 %hheads Hh
  imod Hmask
  imodintro
  isplit
  · ipureintro
    apply bv_eq_of_bytes
    intro j hj
    have h1 := hheads j hj
    have h2 := (h j hj).2
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  · iapply W $$ Hh

/-- A store of an exclusive pair by the running context: the memory model
moves, the new timestamp enters ξ's dirty set (`ctx_store`, over
`memModel_store_excl_any`).  From ANY reservation state (Rocq `resv_any`):
the machine lets the conditional write through whenever no other hart
reserves the footprint, whatever this hart holds; an acquire pair's view
receipt is dropped. -/
theorem ctx_store_excl (σ : MState) (cpu : CPU) (ξ : CtxId) (pa : PAddr) (n : Nat) (w : BitVec (8 * n))
    (r : Option Resv) (hram : ramBytes pa n) (hno : ¬ othersReserve σ.resv cpu pa n) :
    memModel σ ∗ ownCtx cpu ξ ∗ resvFragAny cpu r ⊢@{IProp GF} |==>
      (memModel (σ.store cpu pa n w true) ∗ ownCtx cpu ξ ∗ resvFrag cpu none false ∗
       keyAt (MachGS.era (hlc := hlc) (GF := GF)) ξ (σ.top + 1)) := by
  unfold ownCtx ownCtxAt resvFragAny resvFragAnyAt resvFrag memModel
  iintro ⟨Hmm, ⟨%B, %K, %W, %D, Hctx, #HK, %hBK, #HW, %hDW, #Hels⟩, %acq, Hfrag⟩
  ihave %hW : ⌜W ≤ σ.top⌝ $$ [Hmm HW]
  · iapply memModel_topLb _ σ W $$ [Hmm HW]
    iframe Hmm
    iexact HW
  imod memModel_store_excl_any _ σ cpu pa n w r acq hram hno $$ [$Hmm $Hfrag] with ⟨Hmm, Hfrag, #Hau, #Htop', _⟩
  unfold ctxAt
  icases Hctx with ⟨Hbound, Hdirty⟩
  have hfresh : get? D (σ.top + 1) = none := by
    cases hD : get? D (σ.top + 1) with
    | none => rfl
    | some h =>
      have := (hDW (σ.top + 1) h hD).1
      omega
  imod ghost_map_insert_persist (σ.top + 1) cpu hfresh $$ Hdirty with ⟨Hdirty, #Hdin⟩
  imodintro
  iframe Hmm Hfrag
  isplitr []
  · iexists B, K, (σ.top + 1), (Iris.Std.PartialMap.insert D (σ.top + 1) cpu)
    iframe Hbound Hdirty HK Htop'
    isplit
    · ipureintro; exact hBK
    isplit
    · ipureintro
      intro k h hk
      by_cases hkt : k = σ.top + 1
      · subst hkt
        rw [LawfulPartialMap.get?_insert_eq rfl] at hk
        exact ⟨Nat.le_refl _, Or.inr (Option.some.inj hk).symm⟩
      · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hkt)] at hk
        obtain ⟨h1, h2⟩ := hDW k h hk
        exact ⟨by omega, h2⟩
    · unfold dirtyElems
      imodintro
      iintro %k %h %hk
      by_cases hkt : k = σ.top + 1
      · subst hkt
        rw [LawfulPartialMap.get?_insert_eq rfl] at hk
        obtain rfl := Option.some.inj hk
        unfold dirtyIn
        isplit
        · iexact Hdin
        · iexact Hau
      · rw [LawfulPartialMap.get?_insert_ne (Ne.symm hkt)] at hk
        iapply Hels $$ %k %h %hk
  · unfold keyAt
    iright
    iexists cpu
    isplit
    · unfold dirtyIn
      iexact Hdin
    · iexact Hau

/-! ## The memory leaves -/

/-- The AMO write half always updates the owned bytes when unblocked. -/
theorem swp_sail_mem_write_excl_ctx (cpu : CPU) (kind : AK) (pa : PAddr) (n : Nat)
    (ξ : CtxId) (r : Option Resv) (w w' : BitVec (8 * n))
    (hk : akExcl kind = true) (hsc : akSC kind = false)
    (Φ : Except Unit Unit → IProp GF) :
    ownCtx cpu ξ ∗ resvFragAny cpu r ∗ ctxBytes ξ pa n (DFrac.own 1) w ∗
    ▷ (ownCtx cpu ξ -∗ resvFrag cpu none false -∗ ctxBytes ξ pa n (DFrac.own 1) w' -∗ Φ (.ok ()))
    ⊢ swp cpu (ArchSem.write kind pa n w') Φ := by
  unfold ArchSem.write
  iintro ⟨Hctx, Hfrag, Hb, HΦ⟩
  iloeb as IH
  iapply swp_event_step cpu (.memWrite (ArchSem.request kind pa n) w' 0) (fun v => FreeM.pure v) Φ
  iintro %σ Hσ
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  ihave %hram : ⌜ramBytes pa n⌝ $$ [Hctx Hb Hmem Hmm]
  · ihave %hrd : ⌜∀ tvn, σ.tv cpu ≤ tvn → σ.mem.readBytes (hartAgent cpu) tvn pa n w⌝
        $$ [Hmm Hctx Hmem Hb]
    · iapply ctxBytes_readable σ cpu ξ pa n (DFrac.own 1) w $$ [Hmm Hctx Hmem Hb]
      iframe
    ihave %hmm : ⌜mmOk σ⌝ $$ [Hmm]
    · iapply memModel_mmOk $$ Hmm
    ipureintro
    exact ramBytes_of_readBytes hmm.2.2.2.1 (hrd _ (Nat.le_refl _))
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplit
  · ipureintro
    by_cases hno : othersReserve σ.resv cpu pa n
    · exact Or.inr ⟨σ, hno, rfl⟩
    · refine Or.inl ⟨.ok (), σ.store cpu pa n w' (akExcl kind), ⟨rfl, not_cas_of_excl hk⟩, ?_⟩
      rw [ite_eq_right (show akSC (ArchSem.request kind pa n).accessKind ≠ true by simp [ArchSem.request, hsc])]
      exact Or.inr ⟨hram, hno, rfl, rfl⟩
  inext
  iintro %σ'
  isplit
  · iintro %v %Hev
    obtain ⟨_, Hev⟩ := Hev
    simp only [ArchSem.request, hsc, Bool.false_eq_true, ↓reduceIte] at Hev
    rcases Hev with ⟨hdev, ds₀, hdw, _, _⟩ | ⟨_, hno, rfl, rfl⟩
    · exact absurd hdev (not_devBytes_of_ramBytes hram (devWrite_pos hdw))
    imod ctx_store_excl σ cpu ξ pa n w' r hram hno $$ [$Hmm $Hctx $Hfrag] with ⟨Hmm, Hctx, Hfrag, #Hkey⟩
    imod ctxBytes_update ξ σ.mem pa n w w' (σ.top + 1) (hartAgent cpu) $$ [$Hkey $Hmem $Hb]
      with ⟨Hmem, Hb⟩
    imod Hmask
    imodintro
    rw [hk]
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %(σ.store cpu pa n w' true) %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply swp_ret
      iapply HΦ $$ Hctx Hfrag Hb
  · iintro %Hbk
    obtain ⟨_, hσ⟩ := Hbk
    subst σ'
    imod Hmask
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %σ %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply IH $$ Hctx Hfrag Hb
      inext
      iexact HΦ

/-- SC checks the concrete LR at commit. An owner of the bytes can
reason about either response. Only success spends the write update. -/
theorem swp_sail_mem_sc_ctx (cpu : CPU) (kind : AK) (pa : PAddr) (n : Nat)
    (ξ : CtxId) (r : Option Resv) (w w' : BitVec (8 * n))
    (hk : akExcl kind = true) (hsc : akSC kind = true)
    (Φ : Except Unit Unit → IProp GF) :
    ownCtx cpu ξ ∗ resvFragAny cpu r ∗ ctxBytes ξ pa n (DFrac.own 1) w ∗
    ▷ (∀ ok : Bool, ownCtx cpu ξ -∗ (∃ r' : Option Resv, resvFragAny cpu r') -∗
       ctxBytes ξ pa n (DFrac.own 1) (if ok then w' else w) -∗ Φ (if ok then .ok () else .error ()))
    ⊢ swp cpu (ArchSem.write kind pa n w') Φ := by
  unfold ArchSem.write
  iintro ⟨Hctx, Hfrag, Hb, HΦ⟩
  iloeb as IH
  iapply swp_event_step cpu (.memWrite (ArchSem.request kind pa n) w' 0) (fun v => FreeM.pure v) Φ
  iintro %σ Hσ
  icases machInterp_acc_mem σ cpu $$ Hσ with ⟨Hregs, Hmem, Hmm, Hclose⟩
  ihave %hram : ⌜ramBytes pa n⌝ $$ [Hctx Hb Hmem Hmm]
  · ihave %hrd : ⌜∀ tvn, σ.tv cpu ≤ tvn → σ.mem.readBytes (hartAgent cpu) tvn pa n w⌝
        $$ [Hmm Hctx Hmem Hb]
    · iapply ctxBytes_readable σ cpu ξ pa n (DFrac.own 1) w $$ [Hmm Hctx Hmem Hb]
      iframe
    ihave %hmm : ⌜mmOk σ⌝ $$ [Hmm]
    · iapply memModel_mmOk $$ Hmm
    ipureintro
    exact ramBytes_of_readBytes hmm.2.2.2.1 (hrd _ (Nat.le_refl _))
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplit
  · ipureintro
    by_cases hno : othersReserve σ.resv cpu pa n
    · exact Or.inr ⟨σ, hno, rfl⟩
    · apply Or.inl
      simp only [evStep, ArchSem.request, hsc, ↓reduceIte, scStep]
      cases hm : lrMatches (σ.lr cpu) pa n
      · exact ⟨.error (), _, ⟨trivial, not_cas_of_excl hk⟩, hram, hno, rfl, rfl⟩
      · exact ⟨.ok (), _, ⟨trivial, not_cas_of_excl hk⟩, hram, hno, rfl, rfl⟩
  inext
  iintro %σ'
  isplit
  · iintro %v %Hev
    simp only [evStep, ArchSem.request, hsc, ↓reduceIte, scStep] at Hev
    obtain ⟨_, _, hno, h⟩ := Hev
    split at h
    case isFalse =>
      obtain ⟨rfl, rfl⟩ := h
      imod Hmask
      imodintro
      isplitl [Hregs Hmem Hmm Hclose]
      · rw [show machInterp (GF := GF) (σ.clearLR cpu) = machInterp σ from rfl]
        iapply Hclose $$ %σ %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
      · iapply swp_ret
        ispecialize HΦ $$ %false
        isimp only [Bool.false_eq_true, ↓reduceIte] at HΦ
        iapply HΦ $$ Hctx [Hfrag] Hb
        iexists r
        iexact Hfrag
    obtain ⟨rfl, rfl⟩ := h
    imod ctx_store_excl σ cpu ξ pa n w' r hram hno $$ [$Hmm $Hctx $Hfrag] with ⟨Hmm, Hctx, Hfrag, #Hkey⟩
    imod ctxBytes_update ξ σ.mem pa n w w' (σ.top + 1) (hartAgent cpu) $$ [$Hkey $Hmem $Hb]
      with ⟨Hmem, Hb⟩
    imod Hmask
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · rw [show machInterp (GF := GF) ((σ.store cpu pa n w' true).clearLR cpu) =
            machInterp (σ.store cpu pa n w' true) from rfl]
      iapply Hclose $$ %(σ.store cpu pa n w' true) %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply swp_ret
      ispecialize HΦ $$ %true
      isimp only [↓reduceIte] at HΦ
      iapply HΦ $$ Hctx [Hfrag] Hb
      iexists (none : Option Resv)
      iapply resvFragAny_of cpu none false $$ Hfrag
  · iintro %Hbk
    obtain ⟨_, hσ⟩ := Hbk
    subst σ'
    imod Hmask
    imodintro
    isplitl [Hregs Hmem Hmm Hclose]
    · iapply Hclose $$ %σ %⟨fun _ _ => rfl, rfl⟩ Hregs Hmem Hmm
    · iapply IH $$ Hctx Hfrag Hb
      inext
      iexact HΦ

end MachCSL
