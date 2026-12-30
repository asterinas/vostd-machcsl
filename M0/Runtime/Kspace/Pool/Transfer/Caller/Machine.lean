import M0.Runtime.Kspace.Pool.Transfer.Caller.Stack

/-! All calls, recursive invocations and loop visits share the same
code ownership and translation resource. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} {α : Type} {w : Model α}
    {s t u : State} {pc mid exit : PAddr} {xs : List Site}

structure Machine (p : Program GF) (w : Model α) : Prop where
  config : Config (GF := GF) p.cfg
  bank : imageBank.Within machine.ram
  access : Mapped.Access p.cpu p.cfg p.token
  calls : Callbacks p w

omit [BootWindow] in
theorem Exec.trans (first : Exec p pc s mid t) (last : Exec p mid t exit u) :
    Exec p pc s exit u := by
  unfold Exec at *
  exact Replay.Program.embedTransition (first.append last) fun _ hi =>
    (List.mem_append.mp hi).elim id id

theorem Machine.linear (m : Machine p w)
    (run : Early.run pc s xs imageBank = some (exit,t)) (inside : code xs ⊆ Transfer.rows) :
    Exec p pc s exit t :=
  Replay.Program.embedTransition
    (Early.run_pathWith m.bank p.cpu p.cfg m.config m.access _ _ _ _ _ run)
    (inside.trans m.calls.code)

omit [Board] [BootWindow] [CurCtx] in
theorem Restored.trans {r a b : RegMap} (h : Restored r a) (g : Restored a b) :
    Restored r b := fun i hi => (g i hi).trans (h i hi)

omit [Board] [BootWindow] [CurCtx] in
theorem Restored.upper {r a : RegMap} (h : Restored r a) : Upper r a := by
  intro i hi
  apply h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
  grind only

end M0.Runtime.Kspace.Pool.Transfer.Caller
