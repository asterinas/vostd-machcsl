import MachCSL.Lang
import MachCSL.ArchSem.Events

namespace MachCSL

variable [platform : Board]

/-! ## Reservation sets at the ArchSem memory boundary -/

theorem lrMatches_iff {r : Option PAddr} {pa : PAddr} {n : Nat} :
    lrMatches r pa n = true ↔ r = some (lrBase pa) ∧ (n = 4 ∨ n = 8) ∧ pa.toNat % n = 0 := by
  simp [lrMatches, and_assoc]

theorem afterLR (σ : MState) (cpu : CPU) (pa : PAddr) (n : Nat) (w : BitVec (8 * n))
    (acq : Bool) :
    let σ' := σ.afterExcl cpu pa n w acq true
    σ'.lr cpu = some (lrBase pa) ∧ σ'.resv cpu = none := by
  simp [updCpu, exclSnapshot]

theorem invalidateLR_hit {rs : CPU → Option PAddr} {cpu : CPU} {base pa : PAddr} {n : Nat}
    (held : rs cpu = some base) (pos : 0 < n)
    (hit : (pa - base).toNat < 8 ∨ (base - pa).toNat < n) :
    invalidateLR rs pa n cpu = none := by
  simp only [invalidateLR, held, ite_eq_left (And.intro pos hit)]

theorem invalidateLR_miss {rs : CPU → Option PAddr} {cpu : CPU} {base pa : PAddr} {n : Nat}
    (held : rs cpu = some base)
    (disjoint : 8 ≤ (pa - base).toNat ∧ n ≤ (base - pa).toNat) :
    invalidateLR rs pa n cpu = some base := by
  simp only [invalidateLR, held, Nat.not_lt.mpr disjoint.1, Nat.not_lt.mpr disjoint.2,
    or_self, and_false, ite_false]

theorem lrBase_offset (pa : PAddr) : (pa - lrBase pa).toNat < 8 := by
  have eq : lrBase pa ||| (pa &&& 7#64) = pa := by
    unfold lrBase
    rw [← BitVec.and_or_distrib_left]
    exact BitVec.and_allOnes
  have bound := Nat.or_le_add (a := (lrBase pa).toNat) (b := (pa &&& 7#64).toNat)
  rw [← BitVec.toNat_or, eq] at bound
  have low : (pa &&& 7#64).toNat ≤ 7 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have le : lrBase pa ≤ pa := by
    change (lrBase pa).toNat ≤ pa.toNat
    rw [lrBase, BitVec.toNat_and]
    exact Nat.and_le_left
  rw [BitVec.toNat_sub_of_le le]
  omega

/-- A conflicting store, implicit PTE update, or DMA write breaks a
different hart's reservation, regardless of the data written. -/
theorem conflicting_writes {σ : MState} {cpu writer : CPU} {base pa : PAddr}
    {n : Nat} (w : BitVec (8 * n)) (excl : Bool) (other : cpu ≠ writer)
    (held : σ.lr cpu = some base) (pos : 0 < n)
    (hit : (pa - base).toNat < 8 ∨ (base - pa).toNat < n) :
    (σ.store writer pa n w excl).lr cpu = none ∧
    (σ.publishPte writer pa n w).lr cpu = none ∧
    (σ.storeDma pa n w).lr cpu = none := by
  have dma := invalidateLR_hit held pos hit
  have peer : invalidateStoreLR σ.lr writer pa n cpu = none := by
    simp only [invalidateStoreLR, other, false_and, ite_false, dma]
  exact ⟨peer, peer, dma⟩

section SC

variable {σ σ' : MState} {cpu : CPU} {pa : PAddr} {n : Nat} {w : BitVec (8 * n)}
  {v : Except Unit Unit}

/-- All ordinary SC requests pass through the reservation check at commit. -/
theorem evStep_sc_iff {kind : AK} (sc : akSC kind = true) (ordinary : pteExpected kind = none) :
    evStep cpu (.memWrite (ArchSem.request kind pa n) w 0) σ v σ' ↔
      scStep cpu σ pa n w v σ' := by
  simp [evStep, ArchSem.request, sc, ordinary]

/-- An unblocked SC must use the checked write. The ordinary store and
page-table retry paths cannot bypass the check. -/
theorem hartStep_sc {kind : AK} (sc : akSC kind = true)
    (k : Except Unit Unit → LeanRV64D.SailM Unit) (m' : LeanRV64D.SailM Unit)
    (free : ¬ othersReserve σ.resv cpu pa n) :
    hartStep cpu (ArchSem.write kind pa n w >>= k) σ m' σ' ↔
      ∃ reply, m' = k reply ∧ scStep cpu σ pa n w reply σ' := by
  have ordinary : pteExpected kind = none := by
    cases kind <;> first | rfl | cases sc
  change hartStep cpu (.impure (.inl (.ok (.memWrite (ArchSem.request kind pa n) w 0))) k)
    σ m' σ' ↔ _
  constructor
  · rintro (⟨reply, s, land, step, rfl⟩ | ⟨⟨blocked, _⟩, _⟩ | ⟨expected, equal, _⟩)
    · exact ⟨reply, land, (evStep_sc_iff sc ordinary).mp step⟩
    · exact (free blocked).elim
    · change pteExpected kind = some expected at equal
      rw [ordinary] at equal
      cases equal
  · rintro ⟨reply, land, step⟩
    exact .inl ⟨reply, σ', land, (evStep_sc_iff sc ordinary).mpr step, rfl⟩

theorem scStep_ok_iff :
    scStep cpu σ pa n w (.ok ()) σ' ↔
      ramBytes pa n ∧ ¬ othersReserve σ.resv cpu pa n ∧
      lrMatches (σ.lr cpu) pa n = true ∧ σ' = (σ.store cpu pa n w true).clearLR cpu := by
  cases h : lrMatches (σ.lr cpu) pa n <;> simp [scStep, h]

theorem scStep_error_iff :
    scStep cpu σ pa n w (.error ()) σ' ↔
      ramBytes pa n ∧ ¬ othersReserve σ.resv cpu pa n ∧
      lrMatches (σ.lr cpu) pa n = false ∧ σ' = σ.clearLR cpu := by
  cases h : lrMatches (σ.lr cpu) pa n <;> simp [scStep, h]

/-- The check applies even to a write whose data equals the old value. -/
theorem scStep_consumes (step : scStep cpu σ pa n w v σ') : σ'.lr cpu = none := by
  obtain ⟨_, _, h⟩ := step
  split at h <;> rw [h.2] <;> simp [updCpu]

theorem scStep_without_lr (empty : σ.lr cpu = none) (step : scStep cpu σ pa n w v σ') :
    v = .error () ∧ σ' = σ.clearLR cpu := by
  simpa [empty, lrMatches] using step.2.2

theorem scStep_no_second_success {σ'' : MState} {pa' : PAddr} {n' : Nat} {w' : BitVec (8 * n')}
    (first : scStep cpu σ pa n w v σ') :
    ¬ scStep cpu σ' pa' n' w' (.ok ()) σ'' := by
  intro second
  cases (scStep_without_lr (scStep_consumes first) second).1

end SC

/-- A successful SC excludes a second hart's competing SC on the same
granule even when the first SC did not change the stored value. -/
theorem scStep_excludes_peer {σ σ' : MState} {cpu peer : CPU} {pa : PAddr} {n : Nat}
    {w : BitVec (8 * n)} (step : scStep cpu σ pa n w (.ok ()) σ')
    (other : peer ≠ cpu) (held : σ.lr peer = some (lrBase pa)) : σ'.lr peer = none := by
  obtain ⟨_, _, hm, rfl⟩ := scStep_ok_iff.mp step
  have width := (lrMatches_iff.mp hm).2.1
  have lost := (conflicting_writes w true other held (by omega) (.inl (lrBase_offset pa))).1
  change updCpu (σ.store cpu pa n w true).lr cpu none peer = none
  rw [updCpu, ite_eq_right other]
  exact lost

end MachCSL
