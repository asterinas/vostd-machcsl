import M0.Certificates.Family.Queries.Plan

/-! Bound the size of kernel reductions for long sibling lists. A boundary
is predicted from the first cursor and a record count. The preceding and
following batches both have to match that exact cut. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Batch
open Pattern.Sweep
variable [w : Stack.Window] {pick : Cut → SiteProof w} {dt : File} {d : Data}
  {k : Kind} {c t : Cut}

def chain (pick : Cut → SiteProof w) (dt : File) (d : Data) (k : Kind) (more : Bool) :
    List Form → Cut → Option Cut
  | [], c => some c
  | f::fs, c =>
    (sibling pick dt d k f (if fs.isEmpty then more else true) c).bind
      (chain pick dt d k more fs)

theorem nodes (link : LinkProof pick) {fs : List Form} (ne : fs ≠ []) :
    (Plan.nodes (dt := dt) (d := d) link k fs).apply c = chain pick dt d k false fs c := by
  induction fs generalizing c with
  | nil => contradiction
  | cons f fs ih =>
    rw [Plan.nodes,chain]
    by_cases last : fs = []
    · subst fs
      simp [Plan.one,Plan.length,chain]
    rw [dite_eq_right last]
    have more : fs.isEmpty = false := by simpa using last
    simp only [Plan.length,Plan.seq,Plan.one,more,Bool.false_eq_true,ite_false]
    apply congrArg (Option.bind _)
    funext u
    exact ih last

theorem append {xs ys : List Form} (ne : ys ≠ []) :
    chain pick dt d k false (xs ++ ys) c =
      (chain pick dt d k true xs c).bind (chain pick dt d k false ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons f xs ih =>
    rw [List.cons_append,chain,chain,Option.bind_assoc]
    have more : (xs ++ ys).isEmpty = false := by simp [ne]
    simp only [more,Bool.false_eq_true,ite_false,ite_self]
    apply congrArg (Option.bind _)
    funext u
    exact ih

/-- The visited part of the frame is replaced at every sibling. Its
other cells are inherited from the caller in order. -/
def predict (pick : Cut → SiteProof w) (dt : File) (k : Kind) (c : Cut) (n : Nat) : Cut :=
  let guess : Option Cut := do
    let (_,p,_) ← suggest dt c
    let base := p.delta .body
    let target := match k with
      | .cpu => (List.range (n-1)).foldl (fun pos _ => controllerEnd dt pos) base
      | .core => base + (n-1)*32
    let shift := target-base
    let q ← parameters dt (p.delta .body + shift) (p.delta .names) (p.delta .remaining - shift)
      0 0 0 0 0
    let q := if k = .cpu then q.cpu dt target else q
    let f := (pick c).frame
    return linkResult f k q (c.cells.drop (input f k).cells.length)
  guess.getD c

theorem split {fs : List Form} (n : Nat) (lt : n < fs.length)
    (head : (chain pick dt d k true (fs.take n) c).any (ISA.same (predict pick dt k c n)) = true)
    (tail : (chain pick dt d k false (fs.drop n) (predict pick dt k c n)).any (ISA.same t) = true) :
    (chain pick dt d k false fs c).any (ISA.same t) = true := by
  have ne : fs.drop n ≠ [] := by
    intro nil
    have eq : (fs.drop n).length = fs.length - n := List.length_drop
    rw [nil,List.length_nil] at eq
    omega
  obtain ⟨u,first,eq⟩ := (Option.any_eq_true _ _).mp head
  have sep := append (pick := pick) (dt := dt) (d := d) (k := k) (c := c) (xs := fs.take n) ne
  rw [List.take_append_drop,first,Option.bind_some,← ISA.same_eq eq] at sep
  rw [sep]
  exact tail

theorem sweep {x : Names} {bridge : Checked w d.writable 114} {p : Params}
    {link : LinkProof pick}
    (ne : x.cpus ≠ [] ∧ x.cores ≠ [])
    (cpu : (chain pick dt d .cpu false x.cpus c).any (ISA.same (bridge.piece.initial.cut p)) = true)
    (middle : ((Plan.fixed (d := d) (dt := dt) bridge p).apply
      (bridge.piece.initial.cut p)).any (ISA.same (bridge.piece.final.cut p)) = true)
    (core : (chain pick dt d .core false x.cores (bridge.piece.final.cut p)).any (ISA.same t) = true) :
    ((Plan.sweep (dt := dt) (d := d) link x bridge p).apply c).any (ISA.same t) = true := by
  obtain ⟨u,first,eq⟩ := (Option.any_eq_true _ _).mp cpu
  obtain ⟨v,second,eq'⟩ := (Option.any_eq_true _ _).mp middle
  unfold Plan.sweep Plan.sweepWith
  rw [dite_eq_left ne]
  simp only [Plan.length,Plan.seq,nodes link ne.1,first,Option.bind_some,← ISA.same_eq eq,second,
    ← ISA.same_eq eq',nodes link ne.2,core]

end Batch
end M0.Runtime.Reloc.Family.Queries
