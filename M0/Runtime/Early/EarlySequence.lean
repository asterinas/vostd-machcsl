import M0.Runtime.Early.EarlyCheck

/-! Single-store transition on the first owned span. The source can be
symbolic. Only the effective address and the byte bounds must reduce. -/
namespace M0.Early
open MachCSL LeanRV64D M0.Bare M0.Mapped

theorem run_store {i : Site} {ops : List Site} {pc : Addr} {r : RegMap} {a : Addr}
    {n : Nat} {xs : Bytes} {m : Memory} (op : Store) (rs rt : Reg) (k : BitVec 12)
    (va npc : Addr) (off : Nat)
    (hp : pc = i.pc) (ha : i.act = .store op rs rt k) (hn : i.row.npc i.pc = npc)
    (he : effective r rs k = va) (hl : legal va op.width = true)
    (hc : (Span.mk a n (fun _ => 0)).covers (physical va) op.width = true)
    (ho : (Span.mk a n (fun _ => 0)).offset (physical va) = off) :
    run pc ⟨r, ⟨a, n, xs⟩ :: m⟩ (i :: ops) =
    run npc ⟨r, ⟨a, n, write xs off op.width (op.value (r.get rt))⟩ :: m⟩ ops := by
  change (Span.mk a n xs).covers (physical va) op.width = true at hc
  change (Span.mk a n xs).offset (physical va) = off at ho
  unfold effective at he
  rw [run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Store.run, withWord_eq, applyWord_eq, he, hl, ite_true,
    access, hc, Span.set, ho, Option.map_some, Option.bind_some]

theorem run_append (pc : Addr) (s : State) (xs ys : List Site) :
    run pc s (xs ++ ys) = (run pc s xs).bind (fun q => run q.1 q.2 ys) := by
  induction xs generalizing s pc with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append, run, run]
    split
    · rw [Option.bind_assoc]
      exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)
    rfl

end M0.Early
