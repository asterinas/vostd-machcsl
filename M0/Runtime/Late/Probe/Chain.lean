import M0.Runtime.Late.Probe.Code

/-! The three checks short circuit. Only a ready RCU monitor requires
the early boot information byte, and only two ready objects require
the last byte. Untaken probes need no data ownership. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

structure Status where
  monitor : BitVec 8
  initial : BitVec 8
  final : BitVec 8

structure Flags (s : State) (v : Status) : Prop where
  monitor : Report.Word s.mem (phys rcu.flag) 1 v.monitor
  initial : v.monitor = 2 → Report.Word s.mem (phys early.flag) 1 v.initial
  final : v.monitor = 2 → v.initial = 2 → Report.Word s.mem (phys info.flag) 1 v.final

def stop (v : Status) :=
  if v.monitor = 2 then
    if v.initial = 2 then
      if v.final = 2 then callPC else info.slow
    else early.slow
  else rcu.slow

def result (s : State) (v : Status) :=
  let t := rcu.result s v.monitor
  if v.monitor = 2 then
    let u := early.result t v.initial
    if v.initial = 2 then info.result u v.final else u
  else t

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {s : State} {v : Status}

omit [BootWindow] [CurCtx] in
private theorem frameTail {pc dst : PAddr} {P Q : IProp GF} {xs : Binary.Code}
    (ys : Binary.Code) (h : Binary.path phys K cpu c pc P xs dst Q) :
    Binary.path phys K cpu c pc P (xs ++ ys) dst Q := by
  intro elf ok
  rw [Binary.codeOK_append,Bool.and_eq_true] at ok
  iintro ⟨Hw,H⟩
  icases Binary.windows_append phys elf xs ys $$ Hw with ⟨Hx,_⟩
  iapply h elf ok.1
  iframe Hx H

theorem run (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Access cpu c K)
    (h : Flags s v) :
    Binary.path phys K cpu c KernelResume.backPC (s.own cpu) allRows
      (stop v) ((result s v).own cpu) := by
  have ready : Ready rcu s v.monitor := ⟨h.monitor,fun e => by cases e⟩
  have first := valid hc a rcuLinked ready
  simp only [Binary.Contract.Valid,contract,Site.exitPC] at first
  unfold result stop allRows
  dsimp only
  by_cases monitor : v.monitor = 2
  · rw [ite_eq_left monitor] at first
    simp only [ite_eq_left monitor]
    have second : Ready early (rcu.result s v.monitor) v.initial :=
      ⟨by rw [ready.result.2.2]; exact h.initial monitor,fun _ => ready.result.2.1⟩
    have loadEarly := valid hc a earlyLinked second
    simp only [Binary.Contract.Valid,contract,Site.exitPC] at loadEarly
    rw [show rcu.fallthrough = early.pc by rfl] at first
    refine first.append ?_
    by_cases initial : v.initial = 2
    · rw [ite_eq_left initial] at loadEarly
      simp only [ite_eq_left initial]
      have third : Ready info (early.result (rcu.result s v.monitor) v.initial) v.final :=
        ⟨by rw [second.result.2.2,ready.result.2.2]; exact h.final monitor initial,
          fun e => by cases e⟩
      have loadFinal := valid hc a infoLinked third
      simp only [Binary.Contract.Valid,contract,Site.exitPC] at loadFinal
      rw [show early.fallthrough = info.pc by rfl] at loadEarly
      rw [show info.fallthrough = callPC by rfl] at loadFinal
      exact loadEarly.append loadFinal
    rw [ite_eq_right initial] at loadEarly
    simp only [ite_eq_right initial]
    exact frameTail _ loadEarly
  rw [ite_eq_right monitor] at first
  simp only [ite_eq_right monitor]
  exact frameTail _ first

end M0.Runtime.Late.Probe
