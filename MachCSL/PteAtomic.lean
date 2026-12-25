import MachCSL.Resources
import MachCSL.ArchSem.Events

/-! Atomic S-stage PTE updates at the V2 machine boundary. -/
namespace MachCSL

variable [platform : Board]
open LeanRV64D

/-- An entry address the hardware can read: an aligned RAM word. -/
def pteAddrOk (a : BitVec 64) : Prop := inRam a 8 ∧ a.toNat % 8 = 0

/-- A tagged write cannot use the ordinary store transition. With no
overlapping reservation it must either commit against the actual memory
word or resume the captured step-2 read. -/
theorem hartStep_pte (cpu : CPU) (σ σ' : MState) (pa : PAddr) (n : Nat)
    (old : BitVec 64) (new : BitVec (8*n)) (k : Except Unit Unit → SailM Unit)
    (m' : SailM Unit) (width : n = 4 ∨ n = 8) (aligned : pa.toNat % n = 0)
    (ram : ramBytes pa n) (free : ¬ othersReserve σ.resv cpu pa n) :
    hartStep cpu (ArchSem.write (.AK_PTE_CAS old) pa n new >>= k) σ m' σ' ↔
      (σ.mem.topBytes pa n (BitVec.ofNat _ old.toNat) ∧
        m' = k (.ok ()) ∧ σ' = σ.publishPte cpu pa n new) ∨
      (¬ σ.mem.topBytes pa n (BitVec.ofNat _ old.toNat) ∧ σ' = σ ∧
        ∃ point, σ.walk cpu = some point ∧ point.addr = pa ∧ point.size = n ∧
          m' = point.resume) := by
  change hartStep cpu (.impure (.inl (.ok (.memWrite
    (ArchSem.request (.AK_PTE_CAS old) pa n) new 0))) k) σ m' σ' ↔ _
  constructor
  · rintro (⟨_, _, _, ⟨⟨_, impossible⟩, _⟩, _⟩ | ⟨⟨blocked, _⟩, _⟩ |
      ⟨expected, equal, _, _, _, _, _, result⟩)
    · cases impossible
    · exact (free blocked).elim
    · have h : old = expected := Option.some.inj equal
      subst expected
      exact result
  · intro h
    exact Or.inr (Or.inr ⟨old, rfl, rfl, width, aligned, ram, free, h⟩)

/-- Any stale PTE, including a new physical page with unchanged permissions,
precludes a write. The failing hart retains the current memory and registers. -/
theorem stale_pte_restarts (cpu : CPU) (σ σ' : MState) (pa : PAddr)
    (old new : BitVec 64) (k : Except Unit Unit → SailM Unit) (m' : SailM Unit)
    (aligned : pa.toNat % 8 = 0) (ram : ramBytes pa 8)
    (free : ¬ othersReserve σ.resv cpu pa 8)
    (stale : ¬ σ.mem.topBytes pa 8 old)
    (step : hartStep cpu (ArchSem.write (.AK_PTE_CAS old) pa 8 new >>= k) σ m' σ') :
    σ' = σ ∧ ∃ point, σ.walk cpu = some point ∧ point.addr = pa ∧ point.size = 8 ∧
      m' = point.resume := by
  have h := (hartStep_pte cpu σ σ' pa 8 old new k m' (Or.inr rfl) aligned ram free).mp step
  rw [show BitVec.ofNat (8 * 8) old.toNat = old by simp] at h
  exact (h.resolve_left fun he => stale he.1).2

/-- An implicit update does not consume an unrelated guest LR. -/
theorem publishPte_preserves_reservation (σ : MState) (cpu : CPU) (pa : PAddr)
    (n : Nat) (w : BitVec (8 * n))
    (disjoint : ∀ r, σ.resv cpu = some r → ¬ r.overlaps pa n) :
    (σ.publishPte cpu pa n w).resv = σ.resv := by
  have h : ¬ ∃ r, σ.resv cpu = some r ∧ r.overlaps pa n :=
    fun ⟨r, hr, ho⟩ => disjoint r hr ho
  simp only [MState.publishPte, h, ↓reduceIte]

theorem mmOk_publishPte (σ : MState) (cpu : CPU) (pa : PAddr) (n : Nat)
    (w : BitVec (8 * n)) (hram : ramBytes pa n)
    (hno : ¬ othersReserve σ.resv cpu pa n) (h : mmOk σ) :
    mmOk (σ.publishPte cpu pa n w) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold MState.publishPte
  refine ⟨?_, ?_, ?_, memRam_writeBytes hram h4, h5⟩
  · intro a H hget
    exact FlatMem.writeBytes_histOk σ.mem σ.log pa w (hartAgent cpu) h1 a H hget
  · intro c
    obtain ⟨a1, a2, a3, a4⟩ := h2 c
    simp only [MState.top, List.length_append, List.length_singleton] at *
    exact ⟨by omega, by omega, by omega, fun a => by have := a4 a; omega⟩
  · intro c r hr a v hav
    simp only at hr ⊢
    have hold : σ.resv c = some r ∧ ¬ r.overlaps pa n := by
      by_cases hc : c = cpu
      · subst c
        split at hr
        · simp [updCpu] at hr
        · rename_i hfree
          exact ⟨hr, fun ho => hfree ⟨r, hr, ho⟩⟩
      · have hr' : σ.resv c = some r := by
          split at hr <;> simpa [updCpu, hc] using hr
        exact ⟨hr', fun ho => hno ⟨c, hc, r, hr', ho⟩⟩
    have ha : ∀ j, j < n → a ≠ pa + BitVec.ofNat 64 j := by
      intro j hj he
      exact hold.2 ⟨j, hj, by rw [← he, hav]; rfl⟩
    rw [FlatMem.writeBytes_get?_notin _ _ _ _ _ _ ha]
    exact h3 c r hold.1 a v hav

end MachCSL
