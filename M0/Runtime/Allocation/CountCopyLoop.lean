import M0.Runtime.Allocation.CountCopyStep

/-! Every copied iterator doubleword comes from the original buffer.
The saved caller state above the work area survives this loop. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def Work (m : Memory) := View.available m ⟨(KA.highPA sp).toNat,0x1c8⟩

theorem Work.transport {m t : Memory} (h : Work m) (eq : t.map View.area = m.map View.area) :
    Work t := by unfold Work View.available at *; rwa [eq]

namespace Buffer

structure Moved (m t : Memory) (i : Nat) : Prop extends Writes m t target 80 where
  copy : ∀ j < i, ∃ v : PAddr, Word m (wordAt source j) 8 v ∧ Word t (wordAt target j) 8 v

variable {b : BootConfig} {m t : Memory} {r : RegMap} {i j : Nat} {v : PAddr}

theorem offsets (hi : i < 10) : (wordAt target i).toNat = target.toNat + 8 * i ∧
    (wordAt source i).toNat = source.toNat + 8 * i := by
  have fixed : target.toNat < 2^32 ∧ source.toNat < 2^32 := by decide +kernel
  exact ⟨wordAt_eq (by omega),wordAt_eq (by omega)⟩

theorem cells (space : Work m) (hi : i < 10) :
    Has m (wordAt source i) 8 ∧ Has m (wordAt target i) 8 := by
  have addr := offsets hi
  have fixed : source.toNat = (KA.highPA sp).toNat + 64 ∧
      target.toNat = (KA.highPA sp).toNat + 144 := by decide +kernel
  refine ⟨hasInside space ?_,hasInside space ?_⟩
  all_goals simp only [View.Interval.inside]
  all_goals omega

theorem Moved.extend (h : Moved m t i) (hi : i < 10) (read : Word m (wordAt source i) 8 v)
    (cell : Has t (wordAt target i) 8) :
    Moved m (put (wordAt target i) 8 v t) (i+1) := by
  have addr := (offsets hi).1
  have w := Writes.store t (wordAt target i) 8 v
  refine ⟨h.toWrites.trans (w.widen (by omega) (by omega)),?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact ⟨v,read,same cell v⟩
  obtain ⟨u,read',written⟩ := h.copy j (by omega)
  have loc := (offsets (i := j) (by omega)).1
  exact ⟨u,read',w.keep written (Or.inr (by omega))⟩

theorem loop {allowHigh : Bool} (p : Plan b allowHigh) (space : Work m) (h : Regs r 0) (hi : i ≤ 10) :
    ∃ q : State, program.run b.ram copyPC ⟨r,m⟩ i =
      some ((if i < 10 then copyPC else copyExit),q) ∧ Regs q.regs i ∧
        Keeps r q.regs ∧ Moved m q.mem i := by
  induction i with
  | zero => exact ⟨_,rfl,h,.refl _,.refl _ _ _,fun _ e => False.elim (by omega)⟩
  | succ i ih =>
    obtain ⟨q,run,regs,keep,mem⟩ := ih (Nat.le_of_lt hi)
    change i < 10 at hi
    rw [ite_eq_left hi] at run
    obtain ⟨⟨v,read⟩,cell⟩ := cells space hi
    have sourceEnd : source.toNat + 80 = target.toNat := by decide +kernel
    have loc := (offsets hi).2
    have live := mem.keep read (Or.inr (by omega))
    have ok := mem.has cell
    exact ⟨_,transfer run (first (k := 0) (step p regs hi live ok) rfl),regs.succ v,
      keep.trans (movedKeeps _ _),mem.extend hi read ok⟩

end Buffer
end M0.Runtime.Allocation.Processors
