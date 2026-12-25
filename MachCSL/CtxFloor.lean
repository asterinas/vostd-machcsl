import MachCSL.CtxBoot
import MachCSL.KCtx

/-! View and ownership transport for contexts with buffered stores. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.BI Iris.ProofMode Std

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem viewLbAt_lb (E : EraGS) (cpu : CPU) (K : Nat) :
    viewLbAt E cpu K ⊢@{IProp GF} MonoNat.lb_own (E.viewName cpu) (.ofNat K) := by
  unfold viewLbAt
  iintro ⟨H, _⟩
  iexact H

/-- A fresh running context on this hart (a twin of any running one). -/
theorem ownCtx_new (cpu : CPU) (ξ : CtxId) :
    ownCtx (GF := GF) cpu ξ ⊢ |==> (ownCtx cpu ξ ∗ ∃ ξ' : CtxId, ownCtx cpu ξ') := by
  iintro Hξ
  icases ownCtx_cases cpu ξ $$ Hξ with ⟨%B, %K, %W, %D, Hat, #HK, %hBK, #HW, %hok, #Hels⟩
  ihave #H0 := viewLbAt_le (MachGS.era (hlc := hlc) (GF := GF)) cpu K 0 (Nat.zero_le _) $$ HK
  ihave #Hlb := viewLbAt_lb (MachGS.era (hlc := hlc) (GF := GF)) cpu 0 $$ H0
  imod ownCtx_boot (MachGS.era (hlc := hlc) (GF := GF)) cpu $$ Hlb with ⟨%ξ', Hξ'⟩
  imodintro
  isplitl [Hat]
  · iapply ownCtx_intro cpu ξ B K W D
    iframe Hat
    isplit
    · iexact HK
    isplit
    · ipureintro; exact hBK
    isplit
    · iexact HW
    isplit
    · ipureintro; exact hok
    · iexact Hels
  · iexists ξ'
    iexact Hξ'

/-- A floor row transports between contexts. -/
instance instCtxMorphFloor (lo : Nat) : CtxMorph (GF := GF) (fun ξ => ctxFloor ξ lo) where
  morph ξ ξ' := by
    iintro ⟨Hd, #Hfl⟩
    icases ctxDomAt_cases ξ ξ' _ $$ Hd with ⟨%B, %D, Hat, #Hfl', #Hels, #Hkeys⟩
    ihave %hle : ⌜lo ≤ B⌝ $$ [Hat Hfl]
    · iapply ctxAt_floor ξ _ B D lo $$ [Hat Hfl]
      iframe Hat
      iexact Hfl
    imodintro
    isplitl [Hat]
    · iapply ctxDomAt_intro ξ ξ' _ B D
      iframe Hat
      isplit
      · iexact Hfl'
      isplit
      · iexact Hels
      · iexact Hkeys
    · iapply ctxFloor_le ξ' B lo hle
      iexact Hfl'

/-! ## The floor a lock's words are certified at -/

/-- The justification of the position `t` at ξ: a floor proper (under ξ's
bound), or one of ξ's own buffered stores (the Rocq `lk_floor`'s "wrote"
arm).  The creator of a lock certifies the words it has just STORED this
way: its own store is not under its bound -- its view does not reach its
own store position -- but it is a dirty key of its context, and a store of
its own hart is visible to that hart at every view. -/
def lkFloor (ξ : CtxId) (t : Nat) : IProp GF :=
  keyAt (MachGS.era (hlc := hlc) (GF := GF)) ξ t

instance lkFloor_persistent (ξ : CtxId) (t : Nat) : Persistent (lkFloor (GF := GF) ξ t) := by
  unfold lkFloor; infer_instance
instance lkFloor_timeless (ξ : CtxId) (t : Nat) : Timeless (lkFloor (GF := GF) ξ t) := by
  unfold lkFloor; infer_instance

/-- A lock floor of the running context is cashed into a view receipt and
an authorship bundle: the entries at the floor are visible to the hart
(the Rocq `lk_floor_vis`). -/
theorem ownCtx_lkFloor_vis [CurCtx] (cpu : CPU) (f : Nat) :
    ownCtx (GF := GF) cpu curCtx ∗ lkFloor curCtx f ⊢
      ownCtx cpu curCtx ∗ ∃ (K : Nat) (ts : List (Nat × Agent)),
        viewLb cpu K ∗ ([∗list] p ∈ ts, authoredBy p.1 p.2) ∗
        ⌜f ≤ K ∨ (f, hartAgent cpu) ∈ ts⌝ := by
  unfold lkFloor
  exact ownCtx_key_vis cpu curCtx f

/-- A lock floor row transports between contexts (`ctx_dom_key`). -/
instance instCtxMorphLkFloor (t : Nat) : CtxMorph (GF := GF) (fun ξ => lkFloor ξ t) where
  morph ξ ξ' := by
    unfold lkFloor
    iintro ⟨Hdom, Hkey⟩
    icases ctx_dom_key ξ ξ' _ t $$ [Hdom Hkey] with ⟨Hdom, Hkey⟩
    · iframe
    imodintro
    iframe

theorem ctxStamped_topLb (ξ : CtxId) (T : Nat) : ctxStamped (GF := GF) ξ T ⊢ topLb T ∗ ctxStamped ξ T := by
  iintro H
  icases ctxStamped_cases ξ T $$ H with ⟨%D, Hat, #HT, %hD, #Hels⟩
  isplit
  · iexact HT
  · unfold ctxStamped
    iexists D
    iframe Hat
    isplit
    · iexact HT
    isplit
    · ipureintro; exact hD
    · iexact Hels

end MachCSL
