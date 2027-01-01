import M0.Runtime.Format.KernelFields.Offset

/-! The prefix replay ends at its first formatting call. Its entry
is absent from the replay program, so two derivations reaching it
necessarily have the same length and final machine state. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Mapped Reloc Geometry Allocation Metadata
open M0.Rust.PostFdt Report
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

omit platform in
private theorem terminalBound {bank : RamBank} {entry : PAddr} {s u v : State} {n m : Nat}
    (one : program.run bank entry s n = some (KA.fmtWrite,u))
    (two : program.run bank entry s m = some (KA.fmtWrite,v)) : m ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨k,eq⟩ : ∃ k, m = n + (k+1) := ⟨m-n-1,by omega⟩
  rw [eq,Replay.Program.run_add,one,Option.bind_some] at two
  change program.run bank KA.fmtWrite u (k+1) = _ at two
  rw [Replay.Program.run,Replay.Program.step,terminal] at two
  contradiction

theorem offsetAtLog (c : Certificate img dt i.config.harts)
    (h : Suitable i.config) (ok : i.tailOK img = true) {t : State} {n : Nat}
    (run : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (KA.fmtWrite,t)) : Word t.mem CollectStart.offsetPA 8 KA.linked.offset := by
  obtain ⟨ap,u,exec,args,loaded⟩ := i.offsetAtAP c h ok
  let p := i.plan h
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ p.layout
  obtain ⟨v,first,rel⟩ := R.run start exec
  have space : Allocation.Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    Allocation.spaceTail i img k (i.handoffFile k) _ _ (i.separatedStart k img p.end_le)
  have mapped : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable h)
  obtain ⟨out,last,_,_,keep⟩ := completeRetaining p (i.linearBound p mapped)
    (space.transport (runShape first)) (args.simulate R rel)
  have actual := Replay.Program.chain first last
  have eq := Nat.le_antisymm (terminalBound actual run) (terminalBound run actual)
  rw [eq] at run
  have same := (Prod.mk.inj (Option.some.inj (run.symm.trans actual))).2
  subst t
  exact keep (R.word rel.2 loaded) (by decide +kernel) (by decide +kernel)

end M0.Runtime.Input
