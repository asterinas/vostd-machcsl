import M0.Runtime.Transport.Clear
import M0.Runtime.Transport.Report
import M0.Runtime.Transport.Start
import M0.Runtime.SelectionProof
import M0.Runtime.Count

/-! One partial-memory computation covers every enabled boot hart, every
compatible board and every valid firmware reservation for a single DTB
and placement. No hardware ID is chosen by the computation. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def probe (cfg : BootConfig) (s : State) (budget : Nat) : Option (Nat × Nat) := do
  let hit ← Coverage.search program cfg.ram KA.nodeFind KA.fmtWrite s budget
  if report cfg hit.state then
    return (hit.blocks, Find.pcs.length + Coverage.count program hit.seen)
  else none

def uniform (img : Image) (budget : Nat) := probe i.config (i.commonStart img) budget

theorem uniform_onBoard {other : Board} {fw' : Nat} (j : Input other.hw dt pa fw')
    (img : Image) (budget : Nat) :
    @uniform platform dt pa fw i img budget = @uniform other dt pa fw' j img budget := by
  obtain ⟨r, hr, _⟩ := i
  obtain ⟨r', hr', _⟩ := j
  have eq := Option.some.inj (hr.symm.trans hr')
  subst r'
  rfl

variable {img : Image} {budget n count : Nat}

theorem common_track {t : State} {last : Coverage.Seen}
    (exec : Coverage.track program i.config.ram KA.nodeFind (i.commonStart img)
      Coverage.Seen.empty n = some ((KA.fmtWrite,t),last))
    (observed : Report i.config t) :
    ∃ v, Coverage.track program i.config.ram KA.nodeFind (i.replayStart k img)
      Coverage.Seen.empty n = some ((KA.fmtWrite,v),last) ∧
      reportFor i.config (i.hart k).val v = true := by
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.replayStart k img) := by
    rw [replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ observed.layout
  obtain ⟨v,run,rel⟩ := R.track start exec
  refine ⟨v,run,reportFor_complete (R.report rel observed) ?_⟩
  have mem : v.mem = t.mem ++ [hartSpan (i.hart k).val] := rel.2.2
  rw [mem]
  exact Simulation.hart_word (i.hartId_bound k) rel.2.1

theorem uniform_sound (cert : i.uniform img budget = some (n,count)) :
    i.checkBoot k img budget = some (n,count) := by
  unfold uniform probe at cert
  obtain ⟨hit,search,ok⟩ := Option.bind_eq_some_iff.mp cert
  split at ok
  · rename_i h
    obtain ⟨bound,run⟩ := Coverage.search_sound search
    rw [Coverage.run_track] at run
    obtain ⟨v,exec,rep⟩ := i.common_track k run (report_iff.mp h)
    rw [← Coverage.run_track] at exec
    unfold checkBoot
    rw [Coverage.search_complete terminal exec bound]
    change (if reportFor i.config (i.hart k).val v then
      some (hit.blocks, Find.pcs.length + Coverage.count program hit.seen) else none) = _
    rw [ite_eq_left rep]
    exact ok
  contradiction

/-- The same count and PC coverage hold even with a smaller budget,
as long as the budget still suffices for the actual number of blocks. -/
theorem uniform_exact (cert : i.uniform img budget = some (n,count)) (b : Nat) :
    i.checkBoot k img b = if n ≤ b then some (n,count) else none :=
  i.checkBoot_exact k (i.uniform_sound k cert) b

end M0.Runtime.Input
