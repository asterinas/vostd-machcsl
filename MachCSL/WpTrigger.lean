import MachCSL.DecodeBridge
import MachCSL.UTrigger

/-! The V2 trigger unit is checked even on harts without armed triggers.
Its loops only inspect the pinned registers in this configuration.
The proofs use the same read-only interpreter as the decode bridge. -/
namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem swp_trigger_read (cpu : CPU) {X : Type} (m : SailM X) (x : X)
    (hr : runRead triggerPin m = some (x, true)) (Φ : X → IProp GF) :
    hwConfig cpu ∗ ▷ Φ x ⊢ swp cpu m Φ := by
  have ha : ∀ r v, triggerPin r = some v →
      hwConfig cpu ⊢@{IProp GF} ∃ dq : DFrac, r ↦ᵣ[cpu]{dq} v ∗ (r ↦ᵣ[cpu]{dq} v -∗ hwConfig cpu) := by
    intro r v hv
    unfold triggerPin at hv
    split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
    subst hv
    iintro #H
    iexists DFrac.discard
    isplitr
    · iapply hwConfig_reg cpu _ _ rfl $$ H
    iintro -
    iexact H
  iintro ⟨#Hhw, HΦ⟩
  iapply (swp_runRead cpu triggerPin _ ha m x true hr Φ)
  iframe Hhw
  unfold laterIf
  simp only [ite_true]
  inext
  iintro -
  iexact HΦ

theorem swp_trigger_bind (cpu : CPU) {X Y : Type} (m : SailM X) (x : X)
    (hr : runRead triggerPin m = some (x, true)) (f : X → SailM Y) (Φ : Y → IProp GF) :
    hwConfig cpu ∗ ▷ swp cpu (f x) Φ ⊢ swp cpu (m >>= f) Φ := by
  iintro ⟨#Hhw, HΦ⟩
  iapply swp_bind
  iapply (swp_trigger_read cpu m x hr)
  iframe Hhw
  iexact HΦ

theorem swp_find_highest_priority_pending_trigger (cpu : CPU) (p : Privilege)
    (Φ : Option (Trig_Action × Nat × BitVec 64 × Bool) → IProp GF) :
    hwConfig cpu ∗ ▷ Φ none ⊢ swp cpu (find_highest_priority_pending_trigger p) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ

theorem swp_match_memory_trigger_before (cpu : CPU) (p : Privilege) (pl : MemoryTriggerPayload) (gva : Bool)
    (Φ : Option (Trig_Action × Nat × BitVec 64 × Bool) → IProp GF) :
    hwConfig cpu ∗ ▷ Φ none ⊢ swp cpu (match_memory_trigger_before p pl gva) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ

theorem swp_match_memory_trigger_after (cpu : CPU) (p : Privilege) (pl : MemoryTriggerPayload) (gva : Bool)
    (Φ : Unit → IProp GF) :
    hwConfig cpu ∗ ▷ Φ () ⊢ swp cpu (match_memory_trigger_after p pl gva) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ

theorem swp_match_icount_triggers (cpu : CPU) (p : Privilege) (r : Bool)
    (Φ : Unit → IProp GF) :
    hwConfig cpu ∗ ▷ Φ () ⊢ swp cpu (match_icount_triggers p r) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ

theorem swp_match_itrigger_triggers (cpu : CPU) (i : InterruptType) (p q : Privilege)
    (Φ : Unit → IProp GF) :
    hwConfig cpu ∗ ▷ Φ () ⊢ swp cpu (match_itrigger_triggers i p q) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ

theorem swp_match_etrigger_triggers (cpu : CPU) (e : ExceptionType) (p q : Privilege)
    (Φ : Unit → IProp GF) :
    hwConfig cpu ∗ ▷ Φ () ⊢ swp cpu (match_etrigger_triggers e p q) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ

theorem swp_clear_mcontrol6_matches (cpu : CPU)
    (Φ : Unit → IProp GF) :
    hwConfig cpu ∗ ▷ Φ () ⊢ swp cpu (clear_mcontrol6_matches ()) Φ :=
  swp_trigger_read cpu _ _ (by kernel_rfl) Φ


theorem swp_update_triggers (cpu : CPU) (Φ : Unit → IProp GF) :
    hwConfig cpu ∗ ▷ Φ () ⊢ swp cpu (update_triggers ()) Φ := by
  have ha : ∀ r v, hwVal r = some v →
      hwConfig cpu ⊢@{IProp GF} ∃ dq : DFrac, r ↦ᵣ[cpu]{dq} v ∗ (r ↦ᵣ[cpu]{dq} v -∗ hwConfig cpu) := by
    intro r v hv
    iintro #H
    iexists DFrac.discard
    isplitr
    · iapply hwConfig_reg cpu _ _ hv $$ H
    iintro -
    iexact H
  have hr : runRead hwVal (update_triggers ()) = some ((), true) := by kernel_rfl
  iintro ⟨#Hhw, HΦ⟩
  iapply (swp_runRead cpu hwVal _ ha _ _ true hr Φ)
  iframe Hhw
  unfold laterIf
  simp only [ite_true]
  inext
  iintro -
  iexact HΦ

set_option hygiene false in
macro "swp_triggers" : tactic =>
  `(tactic| (iapply swp_bind
             first
             | iapply swp_find_highest_priority_pending_trigger
             | iapply swp_match_memory_trigger_before
             | iapply swp_match_memory_trigger_after
             | iapply swp_match_icount_triggers
             | iapply swp_match_itrigger_triggers
             | iapply swp_match_etrigger_triggers
             | iapply swp_clear_mcontrol6_matches
             | iapply swp_update_triggers
             iframe Hhw
             inext))

end MachCSL
