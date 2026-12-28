import MachCSL.HwConfig

/-! Weakest preconditions across a page-walk checkpoint. A read-only
computation preserves the current point. A CAS may either return or use
the restart continuation. Both branches can consume the same resources
because the machine takes exactly one of them. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def swpKeep (cpu : CPU) {X : Type} (m : SailM X) (Φ : X → IProp GF) : IProp GF := iprop%
  ∀ (C : SailM X → SailM Unit) (p : Option WalkRead), ⌜MCtx C⌝ →
    (∀ v : X, Φ v -∗ wpHartAt cpu (C (pure v)) p) -∗ wpHartAt cpu (C m) p

theorem swpKeep_swp (cpu : CPU) {X : Type} (m : SailM X) (Φ : X → IProp GF) :
    swpKeep cpu m Φ ⊢ swp cpu m Φ := by
  unfold swpKeep swp wpHart
  iintro H %C %hc HK %p
  iapply H $$ %C %p %hc
  iintro %v HΦ
  iapply HK $$ %v HΦ %p

theorem swpKeep_ret (cpu : CPU) {X : Type} (x : X) (Φ : X → IProp GF) :
    Φ x ⊢ swpKeep cpu (pure x) Φ := by
  unfold swpKeep
  iintro HΦ %C %p %_ HK
  iapply HK $$ HΦ

theorem swpKeep_bind (cpu : CPU) {X Y : Type} (m : SailM X) (f : X → SailM Y) (Φ : Y → IProp GF) :
    swpKeep cpu m (fun v => swpKeep cpu (f v) Φ) ⊢ swpKeep cpu (m >>= f) Φ := by
  unfold swpKeep
  iintro H %C %p %hc HK
  iapply H $$ %(fun m' : SailM X => C (m' >>= f)) %p %(MCtx.bind f C hc)
  iintro %v Hf
  have hret (a : X) : (pure a >>= f) = f a := rfl
  isimp only [hret]
  iapply Hf $$ %C %p %hc HK

theorem swpKeep_readReg (cpu : CPU) (r : Register) (dq : DFrac) (v : RegisterType r)
    (Φ : RegisterType r → IProp GF) :
    r ↦ᵣ[cpu]{dq} v ∗ ▷ (r ↦ᵣ[cpu]{dq} v -∗ Φ v) ⊢ swpKeep cpu (readReg r) Φ := by
  unfold swpKeep readReg Sail.ArchSem.PreSail.readReg
  iintro ⟨Hr, HΦ⟩ %C %point %hc HK
  rw [hc]
  iapply wpHartAt_lift
  iintro %σ %hp Hσ
  icases machInterp_acc_read σ cpu $$ Hσ with ⟨Hregs, Hclose⟩
  ihave %Hv : ⌜σ.regs cpu r = v⌝ $$ [Hregs Hr]
  · icases reg_valid cpu (σ.regs cpu) r dq v $$ [$Hregs $Hr] with %_
    itrivial
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hmask
  isplit
  · ipureintro
    exact ⟨rfl, _, _, Or.inl ⟨σ.regs cpu r, σ, rfl, ⟨rfl, rfl⟩, rfl⟩⟩
  inext
  iintro %m' %σ' %hs _
  rcases hs with ⟨v', s, rfl, ⟨rfl, rfl⟩, rfl⟩ | ⟨hb, _⟩ | hbad
  · imod Hmask
    imodintro
    rw [machInterp_recordWalk]
    isplitl [Hregs Hclose]
    · iapply Hclose $$ Hregs
    · rw [Hv]
      subst point
      isimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, MState.recordWalk, walkAfter, show FreeM.pure v = (pure v : SailM (RegisterType r)) from rfl]
      iapply HK $$ %v
      iapply HΦ $$ Hr
  · exact hb.elim
  · exact hbad.elim

theorem swpKeep_readReg_bind (cpu : CPU) {X : Type} (r : Register) (dq : DFrac)
    (v : RegisterType r) (f : RegisterType r → SailM X) (Φ : X → IProp GF) :
    r ↦ᵣ[cpu]{dq} v ∗ ▷ (r ↦ᵣ[cpu]{dq} v -∗ swpKeep cpu (f v) Φ) ⊢
      swpKeep cpu (readReg r >>= f) Φ := by
  iintro ⟨Hr, HΦ⟩
  iapply swpKeep_bind
  iapply swpKeep_readReg cpu r dq v
  iframe Hr HΦ

theorem swpKeep_readReg_hw (cpu : CPU) (r : Register) (v : RegisterType r)
    (h : hwVal r = some v) (Φ : RegisterType r → IProp GF) :
    hwConfig cpu ∗ ▷ Φ v ⊢ swpKeep cpu (readReg r) Φ := by
  iintro ⟨#Hhw, HΦ⟩
  ihave #Hr := hwConfig_reg cpu r v h $$ Hhw
  iapply swpKeep_readReg cpu r DFrac.discard v
  iframe Hr
  inext
  iintro -
  iexact HΦ

theorem swpKeep_readReg_hw_bind (cpu : CPU) {X : Type} (r : Register) (v : RegisterType r)
    (h : hwVal r = some v) (f : RegisterType r → SailM X) (Φ : X → IProp GF) :
    hwConfig cpu ∗ ▷ swpKeep cpu (f v) Φ ⊢ swpKeep cpu (readReg r >>= f) Φ := by
  iintro ⟨#Hhw, HΦ⟩
  ihave #Hr := hwConfig_reg cpu r v h $$ Hhw
  iapply swpKeep_readReg_bind cpu r DFrac.discard v f Φ
  iframe Hr
  inext
  iintro -
  iexact HΦ

/-- The retry branch returns the resources needed to repeat the physical
read. The success branch continues without a checkpoint requirement. -/
def swpRetry (cpu : CPU) (pa : PAddr) (R : IProp GF) {X : Type}
    (m : SailM X) (Φ : X → IProp GF) : IProp GF := iprop%
  ∀ (C : SailM X → SailM Unit) (resume : SailM Unit), ⌜MCtx C⌝ →
    ((∀ v : X, Φ v -∗ wpHart cpu (C (pure v))) ∧ (R -∗ wpHart cpu resume)) -∗
    wpHartAt cpu (C m) (some ⟨pa, 8, resume⟩)

theorem swpRetry_of_swp (cpu : CPU) (pa : PAddr) (R : IProp GF) {X : Type}
    (m : SailM X) (Φ : X → IProp GF) :
    swp cpu m Φ ⊢ swpRetry cpu pa R m Φ := by
  unfold swpRetry swp wpHart
  iintro H %C %resume %hc HK
  ihave Hs := BI.and_elim_l $$ HK
  iapply H $$ %C %hc Hs

theorem swpRetry_prefix (cpu : CPU) (pa : PAddr) (R : IProp GF) {X Y : Type}
    (m : SailM X) (f : X → SailM Y) (Φ : Y → IProp GF) :
    swpKeep cpu m (fun v => swpRetry cpu pa R (f v) Φ) ⊢ swpRetry cpu pa R (m >>= f) Φ := by
  unfold swpKeep swpRetry
  iintro H %C %resume %hc HK
  iapply H $$ %(fun m' : SailM X => C (m' >>= f)) %(some ⟨pa, 8, resume⟩) %(MCtx.bind f C hc)
  iintro %v Hf
  have hret (a : X) : (pure a >>= f) = f a := rfl
  isimp only [hret]
  iapply Hf $$ %C %resume %hc HK

theorem swpRetry_bind (cpu : CPU) (pa : PAddr) (R : IProp GF) {X Y : Type}
    (m : SailM X) (f : X → SailM Y) (Φ : Y → IProp GF) :
    swpRetry cpu pa R m (fun v => swp cpu (f v) Φ) ⊢ swpRetry cpu pa R (m >>= f) Φ := by
  unfold swpRetry swp
  iintro H %C %resume %hc HK
  iapply H $$ %(fun m' : SailM X => C (m' >>= f)) %resume %(MCtx.bind f C hc)
  isplit
  · ihave Hs := BI.and_elim_l $$ HK
    iintro %v Hf
    have hret (a : X) : (pure a >>= f) = f a := rfl
    isimp only [hret]
    iapply Hf $$ %C %hc Hs
  · iapply BI.and_elim_r $$ HK

end MachCSL
