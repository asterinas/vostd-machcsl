import M0.Runtime.Reloc.Cut

/-! A jump can land inside a checked basic block. Add that entry locally
and replay against the same code rows. A run proved using this dispatcher
implies a MachCSL path over the original rows, even if the original
dispatcher alone could not follow it. -/
namespace M0.Runtime
open MachCSL

namespace Replay.Program

/-- The interval [extra.pc,extra.pc+1) contains just the new dispatch key.
At the greatest address the interval wraps and lookup stays unchanged. -/
def addEntry (p : Program) (extra : Piece) : Program :=
  .fork extra.pc p (.fork (extra.pc + 1) (.leaf extra) p)

variable {p : Program} {extra : Piece} {pc : PAddr}

theorem addEntry_other (ne : pc ≠ extra.pc) :
    (p.addEntry extra).lookup pc = p.lookup pc := by
  rw [addEntry,lookup]
  split
  · rfl
  rw [lookup]
  split
  · rename_i lo hi
    apply False.elim
    apply ne
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.lt_def] at lo hi
    rw [BitVec.toNat_add] at hi
    have unit : (1 : PAddr).toNat = 1 := rfl
    have := Nat.mod_le (extra.pc.toNat + (1 : PAddr).toNat) (2^64)
    omega
  rfl

theorem addEntry_rows (inside : ∀ x ∈ extra.rows, x ∈ p.rows) :
    ∀ x ∈ (p.addEntry extra).rows, x ∈ p.rows := by
  intro x hx
  change x ∈ p.rows ++ (extra.rows ++ p.rows) at hx
  exact (List.mem_append.mp hx).elim id fun h => (List.mem_append.mp h).elim (inside x) id

end Replay.Program

namespace Reloc.Entry
variable [Stack.Window] {p : Replay.Program} {extra : Replay.Piece}
  {pc middle dest : PAddr} {d : Data} {s t u : Model} {m n : Nat}

/-- Successful old traces do not use the missing key. -/
theorem preserve (hole : p.lookup extra.pc = none) (ok : run p d pc s n = some (dest,t)) :
    run (p.addEntry extra) d pc s n = some (dest,t) := by
  induction n generalizing pc s with
  | zero => exact ok
  | succ n ih =>
    rw [run] at ok
    obtain ⟨⟨q,v⟩,stepOk,tail⟩ := Option.bind_eq_some_iff.mp ok
    have ne : pc ≠ extra.pc := by
      intro e
      simp [step,e,hole] at stepOk
    have same : step (p.addEntry extra) d pc s = step p d pc s := by
      unfold step
      rw [Replay.Program.addEntry_other ne]
    rw [run,same,stepOk,Option.bind_some]
    exact ih tail

theorem append (a : run p d pc s m = some (middle,t))
    (b : run p d middle t n = some (dest,u)) : run p d pc s (m+n) = some (dest,u) := by
  induction m generalizing pc s with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
    rw [Nat.zero_add]
    exact b
  | succ m ih =>
    rw [run] at a
    obtain ⟨⟨q,v⟩,h,tail⟩ := Option.bind_eq_some_iff.mp a
    rw [Nat.succ_add,run,h,Option.bind_some]
    exact ih tail

/-- A list of cuts for a query using a local dispatch table. -/
def checked (p : Replay.Program) (d : Data) (c goal : Cut) : List (Nat × Cut) → Prop
  | [] => c = goal
  | (n,q)::xs =>
    ((run p d c.pc c.model n).map fun u => Cut.freeze u.1 u.2) = some q ∧ checked p d q goal xs

variable {c goal q : Cut} {xs : List (Nat × Cut)}

theorem checked.cons (segment :
    ((run p d c.pc c.model n).map fun u => Cut.freeze u.1 u.2) = some q)
    (tail : checked p d q goal xs) : checked p d c goal ((n,q)::xs) := ⟨segment,tail⟩

theorem checked.result (ok : checked p d c goal xs) :
    run p d c.pc c.model (xs.map Prod.fst).sum = some (goal.pc,goal.model) := by
  induction xs generalizing c with
  | nil => change c = goal at ok; subst c; rfl
  | cons x xs ih =>
    obtain ⟨n,q⟩ := x
    obtain ⟨first,tail⟩ := ok
    obtain ⟨⟨pc,s⟩,start,rfl⟩ := Option.map_eq_some_iff.mp first
    have finish := ih tail
    rw [Cut.thaw] at finish
    exact append start finish

/-- A new dispatcher is only an aid to finding the proof. No additional
code bytes or memory resources are required at the MachCSL boundary. -/
theorem path [Board] [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (cpu : CPU) {cfg : MConf}
    (config : Mapped.Config (GF := GF) cfg) {ram : RamBank} (sub : ram.Within machine.ram)
    {e : Env} {st : Early.Bytes} {frame : Early.Bytes → Early.Memory}
    (acc : Backing e d ram frame) (mem : Match e st s.cells)
    (inside : ∀ x ∈ extra.rows, x ∈ p.rows)
    (ok : run (p.addEntry extra) d pc s n = some (dest,t)) :
    ∃ z, Mapped.path (GF := GF) cpu cfg pc ((s.atFrame e st frame).own cpu) p.rows
      dest ((t.atFrame e z frame).own cpu) ∧ Match e z t.cells ∧ Allows d st z := by
  obtain ⟨z,exec,matchZ,allowed⟩ := acc.run_eq mem ok
  refine ⟨z,?_,matchZ,allowed⟩
  exact Replay.Program.embed (Replay.Program.sound _ cpu config sub exec)
    (Replay.Program.addEntry_rows inside)

end Reloc.Entry
end M0.Runtime
