import M0.Runtime.WordCopy.Code
import M0.Runtime.Geometry.MoveLoop
import M0.Runtime.Early.EarlyPreserve

/-! Lift the existing word-by-word memcpy trace to any mapping
resource. The loop invariant and the copied-value theorem are
shared with memory region normalization. -/
namespace M0.Runtime.WordCopy
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris
open Geometry.Move (Call)
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {dst src : PAddr} {n i : Nat} {c : Call}

def nextPC (c : Call) (i : Nat) := if i < c.count then loopPC else afterPC

def Kept (s t : State) : Prop :=
  ∀ k : BitVec 5, k ∉ [14,16,17] → t.regs.get k = s.regs.get k

theorem actual (s : State) (bank : RamBank) :
    program.step bank loopPC s = Early.run loopPC s body bank := by kernel_rfl

theorem keeps (bank : RamBank) (pc : PAddr) (step : Early.run loopPC s body bank = some (pc,t)) :
    Kept s t := by
  have static : ∀ k : BitVec 5, k ∉ [14,16,17] → Early.keeps k body = true := by decide +kernel
  exact fun k ok => Early.run_preserves (static k ok) step

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (ram : b.ram.Within machine.ram)
include hc access p ram

theorem loop (ok : c.Valid) (space : c.Cells s.mem) (regs : c.Regs s.regs 0)
    (hi : i ≤ c.count) :
    ∃ t, Binary.path phys K cpu cfg loopPC (s.own cpu) (code body) (nextPC c i) (t.own cpu) ∧
      Kept s t ∧ c.Moved s.mem t.mem i ∧
      program.run b.ram loopPC s i = some (nextPC c i,t) := by
  induction i with
  | zero =>
    rw [nextPC,ite_eq_left ok.2.2.1]
    have noop := Early.run_pathWith ram cpu cfg hc access loopPC s [] loopPC s rfl
    exact ⟨s,Replay.Program.embedTransition noop (List.nil_subset _),fun _ _ => rfl,
      ⟨.refl _ _ _,fun _ h => False.elim (by omega)⟩,rfl⟩
  | succ i ih =>
    change i < c.count at hi
    obtain ⟨v,first,held,_,prev⟩ := ih (Nat.le_of_lt hi)
    rw [nextPC,ite_eq_left hi] at first prev
    obtain ⟨t,trace,_,_,moved⟩ := Call.loop p ok space regs (i := i+1) hi
    have raw : program.run b.ram loopPC s (i+1) = some (nextPC c (i+1),t) := trace
    have step : Early.run loopPC v body b.ram = some (nextPC c (i+1),t) := by
      rw [Replay.Program.run_add,prev,Option.bind_some,Replay.Program.run] at raw
      rw [actual] at raw
      cases step : Early.run loopPC v body b.ram <;> rw [step] at raw <;> exact raw
    have last := Early.run_pathWith ram cpu cfg hc access _ _ _ _ _ step
    exact ⟨t,Replay.Program.embedTransition (first.append last)
      (fun _ hit => (List.mem_append.mp hit).elim id id),
      fun k safe => (keeps _ _ step k safe).trans (held k safe),moved,trace⟩

end M0.Runtime.WordCopy
