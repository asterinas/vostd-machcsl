import M0.Certificates.Family.Mixed.ISA.Spec

/-! Rebase a checked extension scan and preserve the caller's facts.
The write set excludes the separately maintained intersection words.
The read footprint is checked against the actual masked file and ELF. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family Family.Queries
open Pattern Pattern.ISA

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

namespace Scan

private theorem writes (img : Image) (src : File) (list : Bool) :
    Frame.Allows (framed img src) (writable list) := by
  intro j w
  unfold Scan.writable at w
  split at w <;>
    simp only [framed,Isa.writable,Isa.permit,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at w ⊢ <;> unfold Isa.off at w <;> omega

theorem path {s : Scan} {img : Image} {src dt : File} {h : Mask} {c q : Cut}
    (fixed : Agreement h src dt) (code : s.checked = true)
    (ok : s.applyAt img src h c = some q) :
    Feature.Path (framed img dt) c q s.count := by
  obtain ⟨_,code⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨⟨pos,size⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checks
  cases ok
  obtain ⟨entry,obs⟩ := Bool.and_eq_true_iff.mp checks
  have fixedData : Independent (framed img src) := by
    intro σ addr op x hit
    change featureExtra src addr op = some x at hit
    have base : ∀ k, Enter.extra src addr k = some x → Substitution.value σ x = x :=
      fun k => discover_independent img src σ addr k x
    cases op <;> simp only [featureExtra] at hit <;> try exact base _ hit
    split at hit <;> cases hit
    rfl
  let ys := s.saved p c
  have keep : ∀ y ∈ ys, Frame.outside (writable s.isList) y = true ∧
      Frame.separate (Piece.instantiate p c.model.regs s.piece.initial).cells y = true :=
    fun y hy => Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2
  have fits : Frame.covers (writable s.isList)
      (Piece.instantiate p c.model.regs s.piece.initial).cells
      (Piece.instantiate p c.model.regs s.final).cells ys = true := by
    apply List.all_eq_true.mpr
    intro y hy
    simp only [(keep y hy).1,(keep y hy).2,Bool.true_or,Bool.and_self]
  have path := Piece.attach_run code (fixedData _) (writes img src s.isList) fits obs
  rw [List.filter_eq_self.mpr (fun y hy => (keep y hy).1)] at path
  rw [← Nat.zero_add s.count]
  intro e bank m st a b
  exact Feature.Path.trans (Feature.project entry)
    (Feature.Path.ofAdvance ((framedCompatible fixed img).advance_ok path)) a b

end Scan
end M0.Runtime.Reloc.Feature.Mixed
