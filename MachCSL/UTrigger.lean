import MachCSL.URunRW

/-! V2 checks hardware triggers before and after memory accesses, even when
no trigger is armed. Keep that assumption explicit in the register footprint.
The concrete boot witness is checked separately from arbitrary reset runs. -/
namespace MachCSL

open LeanRV64D LeanRV64D.Functions

def disabledTriggers : Vector Trigger 8 := Vector.replicate 8 (.T_disabled default)

def triggerPin : (r : Register) → Option (RegisterType r)
  | .triggers => some disabledTriggers
  | _ => none

structure TriggersOff (D : UFoot) (s : UWSt) : Prop where
  readable : D.Dr .triggers = true
  disabled : s.file .triggers = disabledTriggers

theorem TriggersOff.walk {D : UFoot} {s : UWSt} (h : TriggersOff D s) (orc : UOrc)
    {X : Type} (m : SailM X) (x : X) (hr : runRead triggerPin m = some (x, true)) :
    runRW D orc s m = some (x, s, orc) := by
  refine runRW_of_runRead D triggerPin orc s ?_ _ _ _ hr
  intro r v hv
  unfold triggerPin at hv
  split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
  subst hv
  exact ⟨h.readable, h.disabled⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem TriggersOff.pending {D : UFoot} {s : UWSt} (h : TriggersOff D s) (orc : UOrc)
    (priv : Privilege) :
    runRW D orc s (find_highest_priority_pending_trigger priv) = some (none, s, orc) :=
  h.walk orc _ _ (by kernel_rfl)

theorem TriggersOff.beforeMem {D : UFoot} {s : UWSt} (h : TriggersOff D s) (orc : UOrc)
    (priv : Privilege) (payload : MemoryTriggerPayload) (gva : Bool) :
    runRW D orc s (match_memory_trigger_before priv payload gva) = some (none, s, orc) :=
  h.walk orc _ _ (by kernel_rfl)

theorem TriggersOff.afterMem {D : UFoot} {s : UWSt} (h : TriggersOff D s) (orc : UOrc)
    (priv : Privilege) (payload : MemoryTriggerPayload) (gva : Bool) :
    runRW D orc s (match_memory_trigger_after priv payload gva) = some ((), s, orc) :=
  h.walk orc _ _ (by kernel_rfl)

theorem TriggersOff.icount {D : UFoot} {s : UWSt} (h : TriggersOff D s) (orc : UOrc)
    (priv : Privilege) (reentrance : Bool) :
    runRW D orc s (match_icount_triggers priv reentrance) = some ((), s, orc) :=
  h.walk orc _ _ (by kernel_rfl)

theorem bootLand_triggers (cpu : CPU) : bootLand cpu .triggers = disabledTriggers := by
  have h : ∀ c : CPU, c = ⟨0, by decide⟩ ∨
      c = ⟨1, by decide⟩ ∨
      c = ⟨2, by decide⟩ ∨
      c = ⟨3, by decide⟩ ∨
      c = ⟨4, by decide⟩ ∨
      c = ⟨5, by decide⟩ ∨
      c = ⟨6, by decide⟩ ∨
      c = ⟨7, by decide⟩ := by decide
  rcases h cpu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show bootLand ⟨0, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨1, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨2, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨3, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨4, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨5, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨6, by decide⟩ .triggers = disabledTriggers by kernel_rfl)
  · exact (show bootLand ⟨7, by decide⟩ .triggers = disabledTriggers by kernel_rfl)

end MachCSL
