import M0.Runtime.FrameAllocator.Find.Proof
import M0.Runtime.FrameAllocator.Start.Link

/-! A successful search returns the first usable index at or after
the input index. No unused table slots are needed. -/
namespace M0.Runtime.FrameAllocator.Find
open MachCSL M0.Early M0.Mapped Metadata Allocation
open M0.Regions.Normalize Iris

set_option maxHeartbeats 800000

variable {rs : List Region} {s t : State} {i j : Nat}

theorem found {j : Nat} (eq : findFrom rs j = some i) :
    j ≤ i ∧ ∃ hi : i < rs.length, rs[i].tag = 8 ∧
      ∀ k (_ : j ≤ k) (lt : k < i), (rs[k]'(Nat.lt_trans lt hi)).tag ≠ 8 := by
  rw [findFrom] at eq
  split at eq
  · rename_i lt
    split at eq
    · rename_i ok
      cases Option.some.inj eq
      exact ⟨Nat.le_refl _,lt,ok,fun _ lo lt => False.elim (by omega)⟩
    rename_i other
    obtain ⟨le,hi,ok,earlier⟩ := found (j := j+1) eq
    refine ⟨by omega,hi,ok,?_⟩
    intro k lo lt
    by_cases same : k = j
    · subst k
      exact other
    exact earlier k (by omega) lt
  contradiction
termination_by rs.length-j

theorem exhausted {j : Nat} (eq : findFrom rs j = none) (k : Nat) (lo : j ≤ k)
    (lt : k < rs.length) : rs[k].tag ≠ 8 := by
  rw [findFrom,dite_eq_left (show j < rs.length by omega)] at eq
  split at eq
  · contradiction
  rename_i other
  by_cases same : k = j
  · subst k
    exact other
  exact exhausted (j := j+1) eq k (by omega) lt
termination_by rs.length-j

theorem ready (start : Start.Ready rs s) (post : Start.Post rs s t) : Ready rs 0 t :=
  ⟨post.regs,post.cursor,start.table.keep post.writes,Nat.zero_le _⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready rs j s) :
    (contract (GF := GF) cpu s rs j).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Find
