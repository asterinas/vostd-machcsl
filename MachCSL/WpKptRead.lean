import MachCSL.WpKptCas

/-! The restart point is the physical leaf read including its entire
continuation. Reopen the invariant on every attempt, since a retry can
observe a different entry. The physical read itself consumes the later,
including when the root is already a leaf. -/
namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem PagingMode.swp_kpt_read_retry (m : PagingMode) [CurCtx] (cpu : CPU) (kind : AK) (pa basis : BitVec 64)
    (hk : akPlain kind = true) (ht : ak_is_ttw kind = true)
    (t : PTree) (M : RegMapF (BitVec 64)) (hmem : (pa, basis) ∈ t.entries m.rootLevel)
    (P : IProp GF) {X : Type} (f : Except Unit (BitVec (8 * 8) × BitVec 0) → SailM X)
    (Φ : X → IProp GF) :
    m.kptOn t M ∗ ownCtx cpu curCtx ∗ ▷ P ∗
    □ (∀ w, ⌜pteVariant basis w⌝ -∗ ownCtx cpu curCtx -∗ P -∗
      swpRetry cpu pa iprop(ownCtx cpu curCtx ∗ P) (f (.ok (w, 0))) Φ)
    ⊢ swp cpu (ArchSem.read kind pa 8 >>= f) Φ := by
  unfold swp
  iintro ⟨#Hkpt, Hctx, HP, #Hf⟩ %C %hc HK
  let o := InstructionEffect.memRead (ArchSem.request kind pa 8)
  let k : o.ret → SailM Unit := fun v => C (f v)
  have eq : C (ArchSem.read kind pa 8 >>= f) = FreeM.impure (.inl (.ok o)) k := hc (.inl (.ok o)) f
  rw [eq]
  iloeb as IH
  unfold wpHart
  iintro %initial
  iapply wpHartAt_lift
  iintro %σ %_ Hσ
  icases m.kpt_readAU cpu t M pa basis hmem $$ [Hkpt Hctx] with ⟨Hctx, %K, %ts, #Hlb, HAU⟩
  · iframe Hctx; iexact Hkpt
  let Q : Except Unit (BitVec (8 * 8) × BitVec 0) → IProp GF
    | .ok (w, _) => iprop(⌜pteVariant basis w⌝)
    | .error _ => iprop(False)
  imod readAU_step cpu kind pa 8 hk K ts Q $$ [Hlb HAU] %σ Hσ with ⟨%hred, H⟩
  · iframe HAU; iexact Hlb
  imodintro
  isplit
  · ipureintro
    obtain ⟨v, s, hv⟩ := hred
    exact ⟨rfl, _, _, Or.inl ⟨v, s, rfl, hv, rfl⟩⟩
  inext
  iintro %m' %σ' %hs _
  rcases hs with ⟨v, s, rfl, he, rfl⟩ | ⟨hb, _⟩ | hbad
  · imod H $$ %v %s %he with ⟨Hσ, Hq⟩
    imodintro
    rw [machInterp_recordWalk]
    iframe Hσ
    change Except Unit (BitVec (8 * 8) × BitVec 0) at v
    rcases v with _ | ⟨w, tag⟩
    · icases Hq with %h
      contradiction
    have htag : tag = 0 := Subsingleton.elim _ _
    subst tag
    icases Hq with %hw
    ihave Ht := Hf $$ %w %hw Hctx HP
    have hpoint (m : SailM Unit) : (s.recordWalk cpu o m).walk cpu = some ⟨pa, 8, m⟩ := by
      simp [o, walkAfter, ArchSem.request, ht, updCpu]
    rw [hpoint]
    unfold swpRetry at *
    iapply Ht $$ %C %_ %hc
    unfold wpHart
    isplit
    · iexact HK
    · iintro ⟨Hctx, HP⟩
      iapply IH $$ Hctx [HP] HK
      inext; iexact HP
  · have h1 : akExcl kind = true := hb.1
    simp [akPlain, h1] at hk
  · exact hbad.elim

abbrev swp_kpt_read_retry [CurCtx] := PagingMode.sv39.swp_kpt_read_retry (GF := GF)

end MachCSL
