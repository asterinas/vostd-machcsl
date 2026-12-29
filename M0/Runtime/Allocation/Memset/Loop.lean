import M0.Runtime.Allocation.Memset.Entry

/-! Store loop with an exact prefix invariant and the writable frame. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {a : PAddr} {bank : RamBank} {n i : Nat} {m t : Memory} {r : RegMap}

theorem Cleared.step (h : Cleared a n m t i) (p : Region bank a n)
    (cells : Space m a n) (more : i < n/8) :
    Cleared a n m (put (wordAt a i) 8 0 t) (i+1) := by
  have w := Writes.store t (wordAt a i) 8 0
  have eq := p.cell (Nat.le_of_lt more)
  refine ⟨h.toWrites.trans (w.widen (by omega) (by omega)), ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      exact same (h.has (cells i more)) _
    apply w.keep (h.zero j (by omega))
    apply Or.inr
    rw [p.cell (by omega)]
    omega
  intro f rest orig
  obtain ⟨g,out⟩ := h.frame f rest orig
  rw [out,put,ite_eq_left (p.cover g more)]
  exact ⟨_,rfl⟩

namespace Loop

def advance (a : PAddr) (i : Nat) (r : RegMap) := r.set 14 (wordAt (direct a) (i+1))

theorem advanceRegs (h : Registers a n i r) : Registers a n (i+1) (advance a i r) :=
  ⟨h.len,h.stop,rfl,h.zero⟩

private theorem branch (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (rv_pc% KA.memset [25]) exitPC ⟨r,m⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ffc))) bank =
      some ((if (r.get 14).ult (r.get 13) then loopPC else exitPC), ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
  rfl

theorem step (p : Region bank a n) (h : Registers a n i r)
    (more : i < n/8) (cell : Has m (wordAt a i) 8) :
    program.step bank loopPC ⟨r,m⟩ = some ((if i+1 < n/8 then loopPC else exitPC),
      ⟨advance a i r, put (wordAt a i) 8 0 m⟩) := by
  have eq : program.step bank loopPC ⟨r,m⟩ =
      (Act.run loopPC (loopPC+2) ⟨r,m⟩ (.store .sd 14 15 0) bank).bind
        (suffixRun memset_at23 1 bank) := by kernel_rfl
  have tail (t : Memory) : suffixRun memset_at23 1 bank (loopPC+2, ⟨r,t⟩) =
      (Act.run (rv_pc% KA.memset [25]) exitPC ⟨r.set 14 (applyWord (· + ·) (r.get 14) 8),t⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ffc))) bank).bind (suffixRun memset_at23 3 bank) := by
    kernel_rfl
  obtain ⟨phys,ok⟩ := p.legal more
  have addr : r.get 14 + BitVec.signExtend 64 (0#12) = wordAt (direct a) i := by
    change r.get 14 + 0#64 = _
    rw [BitVec.add_zero,h.target]
  rw [eq, store (op := .sd) (rs := 14) (rt := 15) (k := 0) addr phys ok cell,
    Option.bind_some, h.zero]
  change suffixRun memset_at23 1 bank (loopPC+2, ⟨r,put (wordAt a i) 8 0 m⟩) = _
  rw [tail, applyWord_eq, h.target, ← wordAt_succ, branch, Option.bind_some]
  have eq : (r.set 14 (wordAt (direct a) (i+1))).get 13 = stop a n := h.stop
  have dst : (r.set 14 (wordAt (direct a) (i+1))).get 14 = wordAt (direct a) (i+1) := rfl
  simp only [dst, eq, p.beforeEnd more, decide_eq_true_eq]
  rfl

theorem run (p : Region bank a n) (h : Registers a n 0 r) (cells : Space m a n)
    (hi : i ≤ n/8) :
    ∃ t : State, Trace bank loopPC ⟨r,m⟩ i (if i < n/8 then loopPC else exitPC) t ∧
      Registers a n i t.regs ∧ Preserves r t.regs ∧ Cleared a n m t.mem i := by
  induction i with
  | zero =>
    have hn : 0 < n/8 := by have := p.minimum; omega
    rw [ite_eq_left hn]
    exact ⟨⟨r,m⟩,.nil,h,fun _ _ => rfl,.refl _ _ _,fun _ hj => False.elim (by omega),
      fun f _ eq => ⟨f,eq⟩⟩
  | succ i ih =>
    have more : i < n/8 := hi
    obtain ⟨⟨s,u⟩,run,regs,keep,prev⟩ := ih (Nat.le_of_lt more)
    rw [ite_eq_left more] at run
    have body := step p regs more (prev.has (cells _ more))
    exact ⟨⟨advance a i s,put (wordAt a i) 8 0 u⟩,.append run (.step .store body),
      advanceRegs regs,keep.trans (.write 14 _),prev.step p cells more⟩

end Loop
end M0.Runtime.Allocation.Memset
