import M0.Runtime.Allocation.History

/-! A single AP iteration executes the actual allocator, copies the
CPU-local page, installs its physical address, advances the slot pointer
and branches. Induction closes the linked outer loop without a supplied
trace, block count or execution-success hypothesis. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

structure Loop (b : BootConfig) (j : Nat) (s : State) : Prop where
  regs : LoopRegs b j s.regs
  mem : Invariant b j s.mem

variable {b : BootConfig} {j : Nat} {s : State} {m : Memory}

/-- Consume the actual allocation result. The caller supplies no relation
between the table slot and d except that the page is accessible. -/
theorem copyStore {r : RegMap} {d : PAddr} {allowHigh : Bool} (p : Plan b allowHigh) (bound : copiesStart b ≤ linearLimit)
    (more : j < b.harts - 1) (page : Page b d) (regs : LoopRegs b j r)
    (ok : r.get 10 = 1) (pa : r.get 11 = d)
    (src : Readable m sourcePA) (dest : Readable m d) (cell : Has m (slot b j) 8) :
    ∃ (t : RegMap) (u : Memory), program.run b.ram pageLink ⟨r,m⟩ 524 =
      some (loopNext b (j+1), ⟨t,put (slot b j) 8 d u⟩) ∧
      LoopRegs b (j+1) t ∧ t.get 3 = r.get 3 ∧ Copied m u d 512 := by
  obtain ⟨⟨s,u⟩, copied, args, gp, data⟩ := copyAndReturn p page regs ok pa src dest
  have store := pointer p bound more args (data.has cell)
  exact ⟨increment b j s,u,transfer copied (first (k := 0) store rfl),args.incremented,gp,data⟩

theorem Loop.body (h : Loop b j s) (p : Plan b)
    (bound : metaStart b ≤ linearLimit) (more : j < b.harts - 1) (hist : History b m s.mem j) :
    ∃ t : State, program.run b.ram loopPC s 538 = some (loopNext b (j+1), t) ∧
      Loop b (j+1) t ∧ t.regs.get 3 = s.regs.get 3 ∧ History b m t.mem (j+1) := by
  obtain ⟨issued, regs, gp, ok, pa, _⟩ := issuePage p more h.regs h.mem.fields
  have backing := h.mem.backing.keep (Shape.returned s.mem pageLink (dst b (j+1)))
  obtain ⟨r,m,copied,updated,preserved,data⟩ :=
    copyStore p (Nat.le_trans (Nat.le_add_right _ _) bound) more (p.page bound more) regs ok pa backing.src
      (backing.dest j more) (backing.cells j more)
  refine ⟨_, transfer issued copied, ⟨updated, h.mem.step p bound more data⟩, preserved.trans gp,
    hist.step p bound more h.mem data⟩

theorem Loop.run (h : Loop b 0 s) (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (hj : j ≤ b.harts - 1) (delta : Changes m s.mem) :
    ∃ t : State, program.run b.ram (loopNext b 0) s (j * 538) = some (loopNext b j, t) ∧
      Loop b j t ∧ t.regs.get 3 = s.regs.get 3 ∧ History b m t.mem j := by
  induction j with
  | zero => exact ⟨s, rfl, h, rfl, delta, fun _ hi => False.elim (by omega)⟩
  | succ j ih =>
    obtain ⟨t, firstRun, inv, gp, hist⟩ := ih (Nat.le_of_lt hj)
    obtain ⟨u, body, out, gp', hist'⟩ := inv.body p bound hj hist
    have pc : loopNext b j = loopPC := ite_eq_left hj
    rw [pc] at firstRun
    rw [Nat.succ_mul]
    exact ⟨u, transfer firstRun body, out, gp'.trans gp, hist'⟩

theorem complete (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (multi : 1 < b.harts) (regs : LoopRegs b 0 s.regs)
    (fields : Fields b s.mem (dst b 0)) (src : Template s.mem)
    (backing : Backing b s.mem) :
    ∃ t : State, program.run b.ram loopPC s ((b.harts-1)*538) = some (exitPC,t) ∧
      LoopRegs b (b.harts-1) t.regs ∧ t.regs.get 3 = s.regs.get 3 ∧
      Report.Allocator b t.mem ∧ ∀ i : Fin (b.harts - 1), Report.Copy b t.mem i := by
  have init : Loop b 0 s :=
    ⟨regs, Nat.zero_le _, backing, fields, src, fun _ h => False.elim (by omega)⟩
  obtain ⟨t,run,inv,gp,_⟩ := init.run p bound (Nat.le_refl _) (.refl _)
  rw [show loopNext b 0 = loopPC from ite_eq_left (show 0 < b.harts - 1 by omega),
    show loopNext b (b.harts-1) = exitPC from ite_eq_right (Nat.lt_irrefl _)] at run
  exact ⟨t, run, inv.regs, gp, inv.mem.report⟩

variable [platform : Board] [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem path (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (bank : b.ram.Within machine.ram) (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (multi : 1 < b.harts) (regs : LoopRegs b 0 s.regs)
    (fields : Fields b s.mem (dst b 0)) (src : Template s.mem) (backing : Backing b s.mem) :
    ∃ t : State, Mapped.path (GF := GF) cpu c loopPC (s.own cpu) program.rows exitPC (t.own cpu) ∧
      LoopRegs b (b.harts-1) t.regs ∧ t.regs.get 3 = s.regs.get 3 ∧
      Report.Allocator b t.mem ∧ ∀ i : Fin (b.harts - 1), Report.Copy b t.mem i := by
  obtain ⟨t,run,facts⟩ := complete p bound multi regs fields src backing
  exact ⟨t, program.sound cpu hc bank run, facts⟩

end M0.Runtime.Allocation
