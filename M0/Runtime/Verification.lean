import M0.Runtime.ProgramLayout
import M0.Runtime.Coverage
import M0.Runtime.ReplayStart
import M0.Runtime.TailMemoryBudget
import M0.Runtime.TailResult

/-! Check startup through the frame metadata log call on a selected hart.
A successful check determines the number of blocks and distinct PCs,
certifies the machine state, and supplies the missing execution premise
for the MachCSL continuation. The board and DTB need no trace annotations. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

structure Linked [platform : Board] (img : Image) : Prop extends ProgramCode img program where
  tailLayout : Input.Tail.layout img = true
  extraSymbols : img.checkSymbols Blocks.extraBindings = true

theorem Linked.ofChecks [platform : Board] {img : Image}
    (previous : FindCode img)
    (code : codeOK img program.rows = true)
    (layout : img.codeLayout program.rows = true)
    (data : Input.Tail.layout img = true)
    (symbols : img.checkSymbols Blocks.extraBindings = true) : Linked img :=
  ⟨⟨previous, code, layout, ProgramLayout.available, ProgramLayout.below, ProgramLayout.covered⟩,
    data, symbols⟩

theorem Linked.onBoard {source : Board} [platform : Board] [BootWindow]
    {img : Image} (h : @Linked source img) : Linked img := by
  obtain ⟨code, data, symbols⟩ := h
  exact ⟨ProgramCode.onBoard code, data, symbols⟩

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def formatGoal (blocks : Nat) : Goal :=
  ⟨blocks, KA.fmtWrite, reportFor i.config (i.hart k).val⟩

/-- A hit must satisfy the full report, including the physical hart ID.
The budget bounds successful blocks in the search, not SC retries. -/
def checkBoot (img : Image) (budget : Nat) : Option (Nat × Nat) := do
  let hit ← Coverage.search program i.config.ram KA.nodeFind KA.fmtWrite (i.replayStart k img) budget
  if reportFor i.config (i.hart k).val hit.state then
    return (hit.blocks, Find.pcs.length + Coverage.count program hit.seen)
  else none

/-- The DTB fixes the visible bank and enabled harts. Two compatible
machines with the same input and boot index therefore run the very same
check, even if their hardware capacities are incomparable. -/
theorem checkBoot_onBoard {other : Board} (j : Input other.hw dt pa fw)
    (l : Fin j.config.harts) (same : k.val = l.val) (img : Image) (budget : Nat) :
    @checkBoot platform dt pa fw i k img budget = @checkBoot other dt pa fw j l img budget := by
  obtain ⟨r, hr, _⟩ := i
  obtain ⟨r', hr', _⟩ := j
  have eq := Option.some.inj (hr.symm.trans hr')
  subst r'
  have indices : k = l := Fin.ext same
  subst l
  rfl

/-- Facts on the exact state that occurs in the continuation. -/
def Result (img : Image) (blocks distinct : Nat) : Prop :=
  ∃ (t : Early.State) (pcs : List PAddr),
    program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) blocks =
      some (KA.fmtWrite, t) ∧
    Report i.config t ∧
    (∃ id : BitVec 32, Report.Word t.mem Rust.hartPA 4 id ∧ id.toNat = (i.hart k).val) ∧
    (Find.pcs ++ pcs).Nodup ∧ (Find.pcs ++ pcs).length = distinct ∧
    ∀ q, q ∈ pcs ↔ Coverage.Visited program i.config.ram KA.nodeFind
      (i.tailStart k img (i.handoffFile k)) blocks q

variable {img : Image} {budget blocks distinct : Nat}

theorem checkBoot_sound (checked : i.checkBoot k img budget = some (blocks, distinct)) :
    blocks ≤ budget ∧ i.accepts k img program (i.formatGoal k blocks) = true ∧
    i.Result k img blocks distinct := by
  unfold checkBoot at checked
  cases h : Coverage.search program i.config.ram KA.nodeFind KA.fmtWrite
      (i.replayStart k img) budget with
  | none => simp [h] at checked
  | some hit =>
    have rc := Coverage.search_sound h
    rw [replayStart_eq] at rc
    obtain ⟨bound, run⟩ := rc
    obtain ⟨hr, unique, count, visited⟩ := Coverage.checked run
    by_cases ok : reportFor i.config (i.hart k).val hit.state = true
    · simp [h, ok] at checked
      obtain ⟨rfl, rfl⟩ := checked
      obtain ⟨report, hart⟩ := reportFor_sound ok
      refine ⟨bound, ?_, hit.state, _, hr, report, hart, unique, ?_, visited⟩
      · simp only [accepts, formatGoal, Replay.Program.executeCached_eq, hr, ok, beq_self_eq_true,
          Bool.and_true]
      · rw [Find.count.1]
        exact count
    · simp [h, ok] at checked

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def formatPoint (img : Image) (blocks : Nat) : Checkpoint GF :=
  i.tailPoint k img program (i.formatGoal k blocks)

variable [Reset.StubWindow]

theorem bootFormat (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true)
    (checked : i.checkBoot k img budget = some (blocks, distinct)) :
    i.bootTo k a img (i.formatPoint (GF := GF) k img blocks) ∧ i.Result k img blocks distinct := by
  obtain ⟨_, accept, result⟩ := i.checkBoot_sound k checked
  refine ⟨i.bootRun k img program _ a args linked.toProgramCode fits ?_ accept, result⟩
  obtain ⟨_, _, _, report, _⟩ := result
  exact i.tailFits linked.tailLayout fits report.capacity

theorem supervisorFormat (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39)
    (checked : i.checkBoot k img budget = some (blocks, distinct)) :
    i.supervisorTo k img (i.formatPoint (GF := GF) k img blocks) ∧ i.Result k img blocks distinct := by
  obtain ⟨_, accept, result⟩ := i.checkBoot_sound k checked
  refine ⟨i.supervisorRun k img program _ linked.toProgramCode fits reserved mapped ?_ accept, result⟩
  obtain ⟨_, _, _, report, _⟩ := result
  exact i.tailFits linked.tailLayout fits report.capacity

end Input
end M0.Runtime
