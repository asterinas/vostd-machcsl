import Verification.M0.Embedded
import M0.Certificates.Family.Queries.Batch
import M0.Certificates.Family.Queries.Property.Sweep
import Verification.M0.Search

/-! Split the reduction at boundaries predicted by the same symbolic pieces
for every file. No target-specific execution or cut proposal is needed. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries Pattern.Sweep
open M0.Artifact (image)
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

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

/-- The cached traversal needs 436 bytes from the end of cpu-map,
whereas the core loop needs only 36. At a boundary before a short
root walk, rebase the cached remaining-length fields by the difference.
The kernel checks the entire proposed state against the traversal. -/
def atMap (b : Bindings) (s : Pattern.ISA.Snapshot) (p : Pattern.Params) : Cut :=
  let missing := 400 - b.bridge.delta .originalLen
  if missing == 0 then s.cut p else
    let shift : Pattern.Arg → Pattern.Arg
      | .lit ⟨.remaining,k⟩ => .lit ⟨.remaining,k - BitVec.ofNat 64 missing⟩
      | x => x
    let state := {s with
      regs := s.regs.map shift
      cells := s.cells.map fun (c : Pattern.Fact) => {c with value := shift c.value}}
    state.cut p

section
local instance : M0.Runtime.Stack.Window := .whole

theorem later_props {dt : File} {x : Names} {p : Bindings}
    (ok : x.chosen.isEmpty = false) :
    laterSweep dt x p =
      Plan.sweep arguments_link x Arguments.bridge2 (Chosen.after dt x p.bridge true) := by
  unfold laterSweep
  rw [ite_eq_right (by simp [ok])]

end

elab "check_later " src:ident ", " p:ident : tactic => do
  let some ns := names (← embedded src) | throwError "no CPU list"
  if ns.chosen.isEmpty then
    Elab.Tactic.evalTactic (← `(tactic| search_rfl))
  else
    Elab.Tactic.evalTactic (← `(tactic| (
      let ns := (names $src).get (by search_rfl)
      let laterParams := Chosen.after $src ns ($p).normal false
      search_boundary (Chosen.saved $src ns (atMap ($p) Arguments.resumed.final laterParams))
      rw [later_props (by search_rfl)]
      search_pass $src, (Chosen.saved $src ns (atMap ($p) Arguments.finish.piece.initial laterParams))
      search_rfl)))

macro "check_arguments " src:ident : tactic =>
  `(tactic| (
    unfold argsFit accepts
    split_search $src, argPlan at p
    search_boundary (Arguments.entry.piece.final.cut p.normal)
    search_pass $src, (atMap p Arguments.toChosen.piece.initial p.normal)
    check_later $src, p))

-- Supply the exact window when elaborating the batch lemmas. Inferring
-- it by reducing the target can force a whole concrete traversal.
macro "check_initrd " src:ident : tactic =>
  `(tactic| (
    letI : Stack.Window := Stack.Window.deep
    unfold initrdFit accepts
    split_search $src, initrdPlan at p
    search_boundary (Initrd.entry.piece.final.cut p.normal)
    search_pass $src, (atMap p Initrd.finish.piece.initial p.normal)
    search_rfl))

local instance : Stack.Window := Stack.Window.deep

theorem flatStart {dt : File} {x : Names} {second : Bool} {start : Option Cut} {post : Cut → Bool}
    (flat : x.flat = true)
    (ok : ((start.bind (Property.Utf8.direct image dt (if second then 134 else 166)).apply).bind
      (Property.Utf8.suffixOf image dt x).apply).any post = true) :
    (start.bind (afterChosen dt x second).apply).any post = true := by
  unfold afterChosen
  rw [dite_eq_left flat]
  cases start <;> exact ok

/-- Keep the initial traversal separate from splitting the children.
Its complete output is consumed by the first check in the batch. -/
def busChildren (dt : File) (x : Names) (pass : RootPass) (tail : Nat) (second : Bool)
    {n : Nat} (entry : Checked Stack.Window.deep deepWrite n) (p : Pattern.Params)
    (c : Cut) (loc : Positions) : Option Cut :=
  let first := Root.toChosen dt (Discover.data image dt) rfl rfl pass x tail entry p
  let chosen := (first.apply c).bind (Property.Utf8.groupAt 26864 image dt x.chosen).apply
  let bus := chosen.bind (Property.Utf8.direct image dt (if second then 134 else 166)).apply
  bus.bind (Property.Utf8.groupAt 26864 image dt (loc.fields.map PropertyInfo.key)).apply

theorem flatBatch {dt : File} {x : Names} {pass : RootPass} {tail : Nat} {second : Bool}
    {n : Nat} {entry : Checked Stack.Window.deep deepWrite n} {p : Pattern.Params}
    {c : Cut} {post : Cut → Bool} (flat : x.flat = true) (has : x.positions.isSome = true)
    (ok : let loc := x.positions.get has
          let start := busChildren dt x pass tail second entry p c loc
          ((Property.Sweep.chain image dt true loc.siblings start).bind
            (Property.Utf8.direct image dt 18).apply).any post = true) :
    ((socPlan dt x pass tail second entry p).apply c).any post = true := by
  unfold socPlan Plan.seq
  exact flatStart flat (Property.Sweep.beginAt has ok)

/-- A split position affects kernel memory use only. At the end of
each group the kernel compares every register and stack cell. -/
elab "check_soc " src:ident ", " second:term ", " frame:term : tactic => do
  let some ns := names (← embedded src) | throwError "no CPU and core sequence"
  let some q := ns.positions | throwError "no SoC children"
  if q.siblings.length ≤ 3 then
    Elab.Tactic.evalTactic (← `(tactic| search_rfl))
  else
    Elab.Tactic.evalTactic (← `(tactic| refine flatBatch (by search_rfl) (by search_rfl) ?_))
    -- The first group includes the caller's root walk and parent fields.
    -- Leave room for them by using just one child at this boundary.
    for j in [:1 + (q.siblings.length-2)/3] do
      let n := Syntax.mkNumLit (if j == 0 then "1" else "3")
      Elab.Tactic.evalTactic (← `(tactic|
        refine Property.Sweep.splitAt $n $second (Property.Sweep.prepare $src $second $frame)
          (by (try dsimp +zetaDelta only); decide +kernel)
          (by as_aux_lemma => search_rfl) ?_))
    Elab.Tactic.evalTactic (← `(tactic| as_aux_lemma => search_rfl))

elab "check_devices " src:ident ", " p:ident : tactic => do
  let some ns := names (← embedded src) | throwError "no device walk"
  if ns.flat then
    Elab.Tactic.evalTactic (← `(tactic| (
      refine fromCut (Reservations.resumed.initial.cut ($p).soc) ?_ ?_
      focus check_soc $src, false, (Reservations.firstFrame.cut ($p).soc)
      search_boundary (Reservations.resumed.final.cut ($p).soc)
      search_pass $src, (atMap ($p) Reservations.toChosenAgain.piece.initial ($p).normal)
      check_soc $src, true, (Reservations.secondFrame.cut ($p).soc))))
  else
    Elab.Tactic.evalTactic (← `(tactic| (
      rw [← Option.bind_assoc,← Option.bind_assoc]
      search_boundary (atMap ($p) Reservations.toChosenAgain.piece.initial ($p).normal)
      search_rfl)))

macro "check_reservations " src:ident : tactic =>
  `(tactic| (
    letI : Stack.Window := Stack.Window.deep
    unfold reserveFit accepts
    split_search $src, reservePlan at p
    search_boundary (Reservations.entry.piece.final.cut p.normal)
    search_pass $src, (atMap p Reservations.toChosen.piece.initial p.normal)
    check_devices $src, p))

end M0.FileChecks
