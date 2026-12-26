import M0.Runtime.Segments
import M0.Runtime.DeviceBoot

/-! The search and coverage instrumentation cannot obstruct a symbolic
proof. A run whose final PC and state meet the specification determines a
successful search at every sufficient budget. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem terminal : program.lookup KA.fmtWrite = none := by kernel_rfl

theorem reportFor_complete {b : BootConfig} {hid : Nat} {s : Early.State}
    (h : Report b s)
    (id : ∃ id : BitVec 32, Report.Word s.mem Rust.hartPA 4 id ∧ id.toNat = hid) :
    reportFor b hid s = true := by
  obtain ⟨id, word, rfl⟩ := id
  simp [reportFor, report_iff.mpr h, id.isLt, word]

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {img : Image} {n budget count : Nat}

theorem checkBoot_of_run {t : Early.State}
    (h : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (KA.fmtWrite,t))
    (report : Report i.config t)
    (id : ∃ id : BitVec 32, Report.Word t.mem Rust.hartPA 4 id ∧ id.toNat = (i.hart k).val)
    (bound : n ≤ budget) :
    ∃ count, i.checkBoot k img budget = some (n,count) := by
  rw [← replayStart_eq, ← Coverage.run_eq] at h
  obtain ⟨⟨_,m⟩, run, he⟩ := Option.map_eq_some_iff.mp h
  dsimp only at he
  subst_vars
  have search := Coverage.search_complete terminal run bound
  unfold checkBoot
  rw [search]
  exact ⟨Find.pcs.length + Coverage.count program m, by simp [reportFor_complete report id]⟩

theorem checkBoot_stable {old : Nat} (h : i.checkBoot k img old = some (n,count))
    (bound : n ≤ budget) : i.checkBoot k img budget = some (n,count) := by
  unfold checkBoot at h ⊢
  cases search : Coverage.search program i.config.ram KA.nodeFind KA.fmtWrite
      (i.replayStart k img) old with
  | none => simp [search] at h
  | some hit =>
    rw [search] at h
    have hb : hit.blocks = n := by
      by_cases ok : reportFor i.config (i.hart k).val hit.state = true
      · simp [ok] at h
        exact h.1
      simp [ok] at h
    rw [Coverage.search_stable terminal search (budget' := budget) (by omega)]
    exact h

theorem checkBoot_exact (h : i.checkBoot k img budget = some (n,count)) :
    ∀ b, i.checkBoot k img b = if n ≤ b then some (n,count) else none := by
  intro b
  split
  · exact i.checkBoot_stable k h (by assumption)
  rename_i small
  cases he : i.checkBoot k img b with
  | none => rfl
  | some pair =>
    obtain ⟨j,c⟩ := pair
    have hj := (i.checkBoot_sound k he).1
    have eq := (i.checkBoot_stable k h (Nat.le_max_left n j)).symm.trans
      (i.checkBoot_stable k he (Nat.le_max_right n j))
    have := (Prod.mk.inj (Option.some.inj eq)).1
    omega

end Input
end M0.Runtime
