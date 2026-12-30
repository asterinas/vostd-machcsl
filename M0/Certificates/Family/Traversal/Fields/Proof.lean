import M0.Certificates.Family.Traversal.Fields.Spec

/-! Every load admitted under the extended mask is admitted by the
ordinary target guard. Only successful runs transfer in this direction.
The untrusted lookup proposal cannot omit an actual instruction. -/
namespace M0.Runtime.Reloc.Family
open MachCSL M0.Early M0.Mapped Allocation Allocation.Processors Node.Cpus
open Family.Queries

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

section
variable [Stack.Window] {h : Mask} {d e : Data}

private theorem Compatible.guardedSites (a : Compatible h d e)
    (pc : PAddr) (s : Model) (xs : List Site) :
    sites h e pc s xs = sites h d pc s xs := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons i xs ih =>
    rw [sites,sites]
    split
    · rename_i ok
      rw [a.act_eq _ _ ok.2]
      exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)
    · rfl

/-- The mask prevents the guard from accepting a read on one side and
rejecting it on the other. Both successes and failures are preserved. -/
theorem Compatible.guardedRun (a : Compatible h d e)
    (pc : PAddr) (s : Model) (n : Nat) :
    run h e pc s n = run h d pc s n := by
  induction n generalizing pc s with
  | zero => rfl
  | succ n ih =>
    have eq : step h e pc s = step h d pc s := by
      simp only [step,a.guardedSites]
    rw [run,run,eq]
    exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)

end

namespace Traversal.Fields

section
variable [Stack.Window] {h h' : Mask} {d e : Data} {pc endPC : PAddr} {s t : Model}
    (relax : ∀ i k, h.outside i k → h'.outside i k)

include relax
omit [Stack.Window] in
private theorem permit (op : Act) (ok : permits h s op = true) :
    permits h' s op = true := by
  cases op <;> try rfl
  simp only [permits] at ok ⊢
  split at ok <;> first | rfl | exact decide_eq_true (relax _ _ (of_decide_eq_true ok))

private theorem sitesRelax {xs : List Site} (ok : sites h d pc s xs = some (endPC,t)) :
    sites h' d pc s xs = some (endPC,t) := by
  induction xs generalizing pc s with
  | nil => exact ok
  | cons x xs ih =>
    rw [sites] at ok
    split at ok
    · rename_i ready
      obtain ⟨⟨p,u⟩,head,tail⟩ := Option.bind_eq_some_iff.mp ok
      rw [sites,ite_eq_left (And.intro ready.1 (permit relax _ ready.2)),head,Option.bind_some]
      exact ih tail
    contradiction

private theorem stepRelax (ok : Family.step h d pc s = some (endPC,t)) :
    Family.step h' d pc s = some (endPC,t) := by
  obtain ⟨b,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,code,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨b,hit,Option.bind_eq_some_iff.mpr ⟨xs,code,sitesRelax relax ok⟩⟩

private theorem runRelax {n : Nat} (ok : run h d pc s n = some (endPC,t)) :
    run h' d pc s n = some (endPC,t) := by
  induction n generalizing pc s with
  | zero => exact ok
  | succ n ih =>
    rw [run] at ok
    obtain ⟨⟨p,u⟩,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    rw [run,stepRelax relax head,Option.bind_some]
    exact ih tail

theorem reuseRun (compatible : Compatible h d e) {n : Nat} {rule : Segments.Rule h d}
    (ok : Segments.run rule n pc s n = some (endPC,t)) :
    run h' e pc s n = some (endPC,t) := by
  rw [Segments.run_eq] at ok
  apply runRelax relax
  rw [compatible.guardedRun]
  exact ok

end

variable {src dt : File} {fields : List Hole}

structure Match (src dt : File) (fields : List Hole) : Prop where
  agree : Agreement (mask src fields) src dt
  weaker : ∀ i k, (mask src fields).outside i k → (scanMask dt).outside i k
  bank : bankSignature dt = bankSignature src

theorem Match.check (ok : accepts src dt fields = true) : Match src dt fields := by
  simp only [accepts,Bool.and_eq_true] at ok
  have bank : bankSignature dt = bankSignature src := by
    have eq := beq_iff_eq.mp ok.2
    have widths := congrArg (fun p : Option Nat × Nat × Nat =>
      (p.1,Fdt.Widths.ofCounts p.2.1 p.2.2)) eq
    simp only [signature,Fdt.Widths.decode] at widths
    obtain ⟨location,cells⟩ := Prod.mk.inj widths
    exact Prod.ext location (Option.some.inj cells)
  refine ⟨Agreement.check ok.1.1,?_,bank⟩
  intro i n outside
  have hit (p : Hole) (mem : p ∈ holes (scanMask dt)) : p.outside i n := by
    obtain ⟨q,old,bounds⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 _ mem)
    have clear : q.outside i n := by
      rcases List.mem_cons.mp old with rfl | rest
      · exact outside.1
      exact outside.2 _ rest
    have inc := of_decide_eq_true bounds
    unfold Hole.outside at clear ⊢
    omega
  exact ⟨hit _ (.head _),fun p mem => hit p (.tail _ mem)⟩

end Traversal.Fields
end M0.Runtime.Reloc.Family
