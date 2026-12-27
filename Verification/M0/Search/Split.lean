import MachCSL.Tactic.Code
import M0.Certificates.Family.Queries.Batch
import Verification.M0.Search

/-! Split the reduction at boundaries predicted by the same symbolic pieces
for every file. No target-specific execution or cut proposal is needed. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries Pattern.Sweep
open M0.Artifact (image)
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

def embedded (src : Syntax) : Elab.Term.TermElabM File := do
  let file ← Elab.Term.elabTermEnsuringType src (some (mkConst ``MachCSL.Binary.File))
  let size ← MachCSL.Tactic.closedNat (mkApp (mkConst ``MachCSL.Binary.File.size) file)
  let mut xs ← MachCSL.Tactic.closedWHNF (mkApp (mkConst ``MachCSL.Binary.File.chunks) file)
  let mut chunks := #[]
  while xs.isAppOf ``List.cons do
    chunks := chunks.push (← MachCSL.Tactic.closedNat xs.getAppArgs[1]!)
    xs ← MachCSL.Tactic.closedWHNF xs.appArg!
  unless xs.isAppOf ``List.nil do throwError "expected an embedded device tree"
  return ⟨size,chunks.toList⟩

theorem fromCut {state : Option Cut} {k : Cut → Option Cut} {post : Cut → Bool} (q : Cut)
    (ok : state.any (Pattern.ISA.same q) = true) (rest : (k q).any post = true) :
    (state.bind k).any post = true := by
  obtain ⟨t,h,eq⟩ := (Option.any_eq_true _ _).mp ok
  rw [h,Option.bind_some,← Pattern.ISA.same_eq eq]
  exact rest

macro "search_rfl" : tactic =>
  `(tactic| ((try dsimp +zetaDelta only); kernel_rfl))

macro "split_search " src:ident ", " plan:ident " at " p:ident : tactic =>
  `(tactic| (
    let x := (names $src).get (by search_rfl)
    let $p := (bindings $src x).get (by search_rfl)
    refine (Option.any_eq_true _ _).mpr ⟨x,by search_rfl,?_⟩
    refine (Option.any_eq_true _ _).mpr ⟨$p,by search_rfl,?_⟩
    unfold $plan
    simp only [Plan.seq, Plan.length, Option.bind_assoc]))

macro "search_boundary " q:term : tactic =>
  `(tactic| refine fromCut $q (by search_rfl) ?_)

/-- The elaborator uses the number of records only to choose a proof
split. Both lengths and all joins are checked by the kernel. -/
elab "check_pass " src:ident : tactic => do
  let some ns := names (← embedded src) | throwError "no CPU and core sequence"
  if ns.cpus.length ≤ batchSize && ns.cores.length ≤ batchSize then
    Elab.Tactic.evalTactic (← `(tactic| search_rfl))
  else
    Elab.Tactic.evalTactic (← `(tactic|
      refine Batch.sweep (by (try dsimp +zetaDelta only); decide +kernel) ?_ (by search_rfl) ?_))
    for xs in [ns.cpus,ns.cores] do
      for _ in [:(xs.length-1)/batchSize] do
        Elab.Tactic.evalTactic (← `(tactic|
          refine Batch.split batchSize (by (try dsimp +zetaDelta only); decide +kernel)
            (by search_rfl) ?_))
      Elab.Tactic.evalTactic (← `(tactic| search_rfl))

macro "search_pass " src:ident ", " q:term : tactic =>
  `(tactic| (
    refine fromCut $q ?_ ?_
    focus check_pass $src))

macro "check_arguments " src:ident : tactic =>
  `(tactic| (
    unfold argsFit accepts
    split_search $src, argPlan at p
    search_boundary (Arguments.entry.piece.final.cut p.normal)
    search_pass $src, (Arguments.middle.piece.initial.cut p.normal)
    search_boundary (Arguments.middle.piece.final.cut p.normal)
    search_pass $src, (Arguments.finish.piece.initial.cut p.normal)
    search_rfl))

-- Supply the exact window when elaborating the batch lemmas. Inferring
-- it by reducing the target can force a whole concrete traversal.
macro "check_initrd " src:ident : tactic =>
  `(tactic| (
    letI : Stack.Window := Stack.Window.deep
    unfold initrdFit accepts
    split_search $src, initrdPlan at p
    search_boundary (Initrd.entry.piece.final.cut p.normal)
    search_pass $src, (Initrd.finish.piece.initial.cut p.normal)
    search_rfl))

macro "check_reservations " src:ident : tactic =>
  `(tactic| (
    letI : Stack.Window := Stack.Window.deep
    unfold reserveFit accepts
    split_search $src, reservePlan at p
    search_boundary (Reservations.entry.piece.final.cut p.normal)
    search_pass $src, (Reservations.middleFirst.piece.initial.cut p.normal)
    search_boundary (Reservations.middleFirst.piece.final.cut p.normal)
    search_boundary (Reservations.middleRest.piece.final.cut p.normal)
    search_boundary (Reservations.middleBetween.piece.initial.cut p.between)
    search_boundary (Reservations.middleBetween.piece.final.cut p.between)
    search_boundary (Reservations.middleLast.piece.initial.cut p.normal)
    search_boundary (Reservations.middleLast.piece.final.cut p.normal)
    search_pass $src, (Reservations.exitFirst.piece.initial.cut p.normal)
    search_boundary (Reservations.exitFirst.piece.final.cut p.normal)
    search_boundary (Reservations.exitRest.piece.final.cut p.normal)
    search_boundary (Reservations.exitBetween.piece.initial.cut p.between)
    search_boundary (Reservations.exitBetween.piece.final.cut p.between)
    search_boundary (Reservations.exitLast.piece.initial.cut p.normal)
    search_rfl))

end M0.FileChecks
