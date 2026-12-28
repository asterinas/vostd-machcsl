import M0.Certificates.Family.Restricted.Spec

/-! Execute the actual ISA loop. The extra rule only consumes a disabled
round. In particular it cannot drop an enabled CPU from the intersection. -/

namespace M0.Runtime.Reloc.Family.Restricted
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Feature

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {img : Image} {src dt : File} {c : Cut} {rs : List Round} {p : Plan} {extra : List Nat}

theorem Prefix.run (path : Prefix img src extra c rs) (a : Agreement (scanMask src) src dt)
    (seen : Bool) (sub : Subset src dt rs extra)
    (allowed : rs.all (Round.supports src dt) = true)
    (active : (seen || rs.any (Round.enabled src dt)) = true) :
    ∃ t, Path (data img dt) (invariant c seen) t (rs.map (Round.blocks src dt)).sum ∧ Final t := by
  induction path generalizing seen with
  | suffix loop => exact Feature.iterate a _ seen loop allowed active
  | @step c r rest check _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at allowed
    rw [List.any_cons,← Bool.or_assoc] at active
    obtain ⟨t,tail,last⟩ := ih _ (fun x hx => sub x (.tail _ hx)) allowed.2 active
    exact ⟨t,Path.trans (Round.path a seen check allowed.1) tail,last⟩
  | @skip c r rest inactive locked hdr check _ ih =>
    have off : r.enabled src dt = false := Bool.eq_false_iff.mpr fun h =>
      (sub r (.head _) h).elim (fun on => Bool.false_ne_true (inactive.symm.trans on)) locked
    rw [List.all_cons,Bool.and_eq_true] at allowed
    rw [List.any_cons,off,Bool.false_or] at active
    have failed : hit src dt r.pos false = true := by
      simpa only [Round.supports,off,Bool.false_or] using allowed.1
    obtain ⟨q,run,cover⟩ := part (framedCompatible (focus a hdr failed) img) check
    obtain ⟨t,tail,last⟩ := ih seen (fun x hx => sub x (.tail _ hx)) allowed.2 active
    have head : Path (data img dt) (invariant c seen) (invariant r.out seen)
        (r.blocks src dt) := by
      rw [Round.blocks,off,ite_eq_right (by decide)]
      exact Path.trans (preserve run seen) (preserve (project cover) seen)
    exact ⟨t,Path.trans head tail,last⟩

theorem Valid.verify (proof : Valid img src p extra) (a : Agreement (scanMask src) src dt)
    (sub : Subset src dt p.rounds extra) (allowed : p.supports src dt = true) :
    Verified img dt (p.blocks src dt) := by
  obtain ⟨status,active⟩ := Bool.and_eq_true_iff.mp allowed
  obtain ⟨q,run,last⟩ := part (a.features img) proof.1
  obtain ⟨t,tail,post⟩ := proof.2.run a false sub status (by simpa using active)
  exact ⟨t,Path.trans (run.trans (project last)) tail,post⟩

/-- The original probe and its block count are valid for every target
that keeps all five bytes of each source status. -/
theorem Valid.evidence (proof : Valid img src p extra) (stable : p.stable src = true) :
    Family.FeatureProof img src (p.blocks src src) :=
  Plan.transfer stable fun a sub => proof.verify a (fun r hr on => .inl (sub r hr on))

end M0.Runtime.Reloc.Family.Restricted
