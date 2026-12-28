import M0.Runtime.Allocation.FillEntry

/-! Prove a complete run of memset's linked store loop. The induction
length is computed from the enabled AP count, with no fixed page count. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

structure Cleared (b : BootConfig) (m t : Memory) (i : Nat) : Prop extends
    Writes m t (table b) (tableBytes b) where
  zero : ∀ k < i, Word t (slot b k) 8 0

variable {b : BootConfig} {i : Nat} {m t : Memory} {r : RegMap}

theorem Cleared.step (h : Cleared b m t i) {allowHigh : Bool} (p : Plan b allowHigh) (cells : TableSpace b m)
    (more : i < wordCount b) : Cleared b m (put (slot b i) 8 0 t) (i+1) := by
  have w := Writes.store t (slot b i) 8 0
  have hi := p.cellTop more
  have eq := p.cell_eq (Nat.le_of_lt more)
  rw [← p.tableEnd] at hi
  refine ⟨h.toWrites.trans (w.widen (by omega) hi), ?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact same (h.has (cells i more)) _
  apply w.keep (h.zero j (by omega))
  apply Or.inr
  rw [p.cell_eq (by omega)]
  omega

namespace FillLoop

def advance (b : BootConfig) (i : Nat) (r : RegMap) := r.set 14 (ptr b (i+1))

theorem advanceRegs (h : FillRegs b i r) : FillRegs b (i+1) (advance b i r) :=
  ⟨⟨⟨h.sp,h.count,h.page,h.todo⟩,h.link,h.tablePtr,h.linear⟩, h.len, h.stop, rfl,h.zero⟩

private theorem branch (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (fillStart+0x4c) fillExit ⟨r,m⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ffc))) bank =
      some ((if (r.get 14).ult (r.get 13) then fillPC else fillExit), ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
  rfl

theorem step {allowHigh : Bool} (p : Plan b allowHigh) (limit : copiesStart b ≤ linearLimit) (h : FillRegs b i r)
    (more : i < wordCount b) (cell : Has m (slot b i) 8) :
    program.step b.ram fillPC ⟨r,m⟩ = some ((if i+1 < wordCount b then fillPC else fillExit),
      ⟨advance b i r, put (slot b i) 8 0 m⟩) := by
  have eq : program.step b.ram fillPC ⟨r,m⟩ =
      (Act.run fillPC (fillPC+2) ⟨r,m⟩ (.store .sd 14 15 0) b.ram).bind
        (suffixRun b664 1 b.ram) := by kernel_rfl
  have tail (t : Memory) : suffixRun b664 1 b.ram (fillPC+2, ⟨r,t⟩) =
      (Act.run (fillStart+0x4c) fillExit ⟨r.set 14 (applyWord (· + ·) (r.get 14) 8),t⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ffc))) b.ram).bind (suffixRun b664 3 b.ram) := by
    kernel_rfl
  obtain ⟨phys,ok⟩ := p.cellLegal limit more
  have addr : r.get 14 + BitVec.signExtend 64 (0#12) = ptr b i := by
    change r.get 14 + 0#64 = _
    rw [BitVec.add_zero,h.target]
  rw [eq, store (op := .sd) (rs := 14) (rt := 15) (k := 0) addr phys ok cell,
    Option.bind_some, h.zero]
  change suffixRun b664 1 b.ram (fillPC+2, ⟨r,put (slot b i) 8 0 m⟩) = _
  rw [tail, applyWord_eq, h.target, ← ptr_succ, branch, Option.bind_some]
  have eq : (r.set 14 (ptr b (i+1))).get 13 = stop b := h.stop
  have dst : (r.set 14 (ptr b (i+1))).get 14 = ptr b (i+1) := rfl
  simp only [dst, eq, p.lessStop limit more, decide_eq_true_eq]
  rfl

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (limit : copiesStart b ≤ linearLimit) (h : FillRegs b 0 r)
    (cells : TableSpace b m) (hi : i ≤ wordCount b) :
    ∃ t : State, program.run b.ram fillPC ⟨r,m⟩ i =
        some ((if i < wordCount b then fillPC else fillExit), t) ∧
      FillRegs b i t.regs ∧ t.regs.get 3 = r.get 3 ∧ Cleared b m t.mem i := by
  induction i with
  | zero =>
    have hn : 0 < wordCount b := by
      have := p.words.2
      omega
    rw [ite_eq_left hn]
    exact ⟨⟨r,m⟩, rfl, h, rfl, .refl _ _ _, fun _ h => False.elim (by omega)⟩
  | succ i ih =>
    have more : i < wordCount b := hi
    obtain ⟨⟨s,u⟩, run, regs, gp, prev⟩ := ih (Nat.le_of_lt more)
    rw [ite_eq_left more] at run
    have body := step p limit regs more (prev.has (cells _ more))
    exact ⟨⟨advance b i s,put (slot b i) 8 0 u⟩, transfer run (first (k := 0) body rfl),
      advanceRegs regs, gp, prev.step p cells more⟩

end FillLoop
end M0.Runtime.Allocation
