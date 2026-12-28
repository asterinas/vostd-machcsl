import M0.Certificates.Family.Restricted.Proof

/-! Tie enabled status offsets to real CPU rounds. Reuse the ordinary
RAM, property, metadata and child traversal checks. The active count
and ISA mask must agree for the very same target bytes. -/

namespace M0.Runtime.Reloc.Family.Restricted
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Feature

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {img : Image} {src dt : File} {n i : Nat} {p : Plan}
  {c : Family.Certificate img src n} {extra : List Nat}

theorem enabled (ok : accepts src dt extra = true)
    (pos : i ∈ Feature.Canonical.offsets src) (active : Raw.on dt i = true) :
    Raw.on src i = true ∨ i ∈ extra := by
  have flag := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i pos
  simpa only [active,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] using flag

theorem subset (checks : ReadChecks c p.rounds) (ok : accepts src dt extra = true) :
    Subset src dt p.rounds extra := by
  intro r hr hit
  have pos : r.pos ∈ Feature.Canonical.offsets src := checks.positions ▸ List.mem_map_of_mem hr
  simp only [Round.enabled,Feature.hit,List.all_eq_true,List.mem_range,beq_iff_eq] at hit
  have on : Raw.on dt r.pos = true := by
    unfold Raw.on
    rw [← Census.stringEq hit,checks.samples _ pos true,beq_self_eq_true]
  rcases enabled ok pos on with active | ready
  · left
    have encoded : Raw.encoded src r.pos = true := by rw [Raw.encoded,active]; exact active
    have fact := Raw.hit_of_encoded encoded (checks.samples _ pos)
    rwa [active] at fact
  · exact .inr ready

theorem profile (checks : ReadChecks c p.rounds) (valid : Valid img src p extra) :
    Profile img src extra := by
  intro dt ok
  refine checks.transport (Bool.and_eq_true_iff.mp ok).1 ?_
  intro a status active
  exact ⟨_,valid.verify a (subset checks ok) (Raw.supports status active)⟩

/-- Clients that only disable CPUs can continue to use the original
restriction. No extra ISA checks are needed to forget permissions. -/
theorem Profile.restrict (u : Profile img src extra) {keep : List Nat} (sub : keep ⊆ extra) :
    Profile img src keep := by
  intro dt ok
  apply u
  obtain ⟨raw,slots⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨raw,List.all_eq_true.mpr ?_⟩
  intro j hj
  have old := List.all_eq_true.mp slots j hj
  rw [Bool.or_eq_true,List.contains_iff_mem] at old ⊢
  exact old.imp_right fun h => sub h

/-- In particular one may also reuse an ordinary unrestricted source
in the restricted client. -/
theorem ofUniform (u : Uniform img src) : Profile img src extra :=
  fun ok => u.instantiate (Bool.and_eq_true_iff.mp ok).1

end M0.Runtime.Reloc.Family.Restricted
