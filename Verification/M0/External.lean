import Verification.M0.TablePlan
import Verification.M0.Derive
import Verification.M0.Restricted

/-! Dispatch to a cached layout when possible. A cache miss is checked
with the symbolic parser. If the fast ISA pattern misses, check a
file-specific plan for both branches of every slot. If the child
pattern or search footprints change, replay the queries. When the
branches do not join, check the actual selected path. Every path
produces the same file and launch proof obligations. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

/-- Check the table lookup and placement once. In particular the
equality to the ordinary planner does not require evaluating it. -/
theorem lookup {templates : List File}
    (layouts : VerifiedLayouts image templates)
    {src tree : File} (t : CpuTable src) (mem : src ∈ templates) (valid : t.Valid)
    (ok : t.accepts tree = true) :
    BootFile tree ∧ propose tree = some (planFor src (t.extract tree)) :=
  checkedTable t (layouts src mem) valid (by simp [fromTable,ok])

private inductive Match where
  | table (i : Nat)
  | raw
  | miss

private def selectLayout (inputs : Array Ident) (target : File) : Term.TermElabM Match := do
  for ref in inputs, i in [:inputs.size] do
    let base ← embedded ref
    if let some t := CpuTable.read base then
      if decide t.Valid then
        if t.accepts target then return .table i
        continue
    if Raw.compatible base target then return .raw
  return .miss

private def emitPlan (src plan eq : Ident) : CommandElabM Unit := do
  elabCommand (← `(def $plan : Option Proposal := launch_plan% $src))
  elabCommand (← `(theorem $eq : propose $src = $plan := by kernel_rfl))

private def emitResult (src name file plan eq : Ident) : CommandElabM Unit := do
  elabCommand (← `(theorem $name [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
      {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
      Result (GF := GF) $src none none $plan := by
    rw [← $eq]
    exact BootFile.result $file))

/-- A fallback constructs the file proof only on a miss. In particular a
cached all-selections proof takes precedence over a fresh ISA execution. -/
def verifyInput (src : Ident) (inputs : Array Ident) (layouts name : Ident)
    (fallback : Ident → CommandElabM Unit) : CommandElabM Unit := do
  let hit ← liftTermElabM do selectLayout inputs (← embedded src)
  let decl := fun (suffix : String) => mkIdent (name.getId.appendAfter suffix)
  let file := decl "File"
  let plan := decl "Plan"
  let eq := decl "Plan_eq"
  match hit with
  | .table i =>
    let base := inputs[i]!
    let t := decl "Table"
    let check := decl "Lookup"
    let mut mem ← `(List.Mem.head _)
    for _ in [:i] do mem ← `(List.Mem.tail _ $mem)
    logInfo m!"{src.getId.eraseMacroScopes} matches the verified CPU table of {base.getId.eraseMacroScopes}"
    elabCommand (← `(def $t : CpuTable $base := (CpuTable.read $base).get (by kernel_rfl)))
    elabCommand (← `(def $plan : Option Proposal := some (planFor $base (CpuTable.extract $t $src))))
    elabCommand (← `(theorem $check : BootFile $src ∧ propose $src = $plan :=
      lookup (templates := [$[$inputs],*]) $layouts $t $mem (by decide +kernel) (by kernel_rfl)))
    elabCommand (← `(theorem $file : BootFile $src := And.left $check))
    elabCommand (← `(theorem $eq : propose $src = $plan := And.right $check))
  | other =>
    if let .raw := other then
      logInfo m!"{src.getId.eraseMacroScopes} matches a checked DTB layout"
      elabCommand (← `(theorem $file : BootFile $src :=
        BootFile.reuse (templates := [$[$inputs],*]) $layouts (by unfold Runtime.SupportedDTB; kernel_rfl)))
    else
      fallback file
    emitPlan src plan eq
  emitResult src name file plan eq

def freshInput (src file : Ident) : CommandElabM Unit := do
  logInfo m!"Checking the parser for a new DTB layout at {src.getId.eraseMacroScopes}"
  deriveFile src file

/-- Both the template list and its proof may live in another module.
The fast path only reads target bytes at the checked source positions
and compares the immutable bytes, without parsing the target tree. -/
elab "verify_input " src:ident " using " "[" refs:ident,* "] " layouts:ident
    " as " name:ident : command =>
  verifyInput src refs.getElems layouts name (freshInput src)

/-- A cache that supplies a file proof can share the ordinary launch planner.
Always compute the placement from the target, even on a cache hit. -/
def emitCachedInput (target name : Ident) (proof : Term) : CommandElabM Unit := do
  let decl := fun (suffix : String) => mkIdent (name.getId.appendAfter suffix)
  let file := decl "File"
  let plan := decl "Plan"
  let eq := decl "Plan_eq"
  elabCommand (← `(theorem $file : BootFile $target := $proof))
  emitPlan target plan eq
  emitResult target name file plan eq

/-- Reuse all checked CPU branches, even for initially disabled slots. Reject unsupported
changes without generating another parser certificate. -/
elab "verify_input " target:ident " using_restricted " src:ident ", " profile:ident
    " as " name:ident : command => do
  emitCachedInput target name (← `(BootFile.of_mixed (src := $src) $profile (by kernel_rfl)))

/-- A different boot hart or firmware reservation does not change
the resource decode. Reuse the certified resources of the first plan. -/
def replan (tree : File) (initial : Option Proposal) (wanted reserve : Option Nat) : Option Proposal :=
  initial.map fun p => planFor tree p.resources wanted reserve

theorem replan_eq {tree : File} {initial : Option Proposal} (checked : propose tree = initial)
    (wanted reserve : Option Nat) :
    propose tree wanted reserve = replan tree initial wanted reserve := by
  rw [← checked]
  simp [replan,propose,planFor,Function.comp_def]

theorem BootFile.request [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {tree : File} {initial : Option Proposal} (file : BootFile tree)
    (checked : propose tree = initial) (wanted reserve : Option Nat) :
    Result (GF := GF) tree wanted reserve (replan tree initial wanted reserve) := by
  rw [← replan_eq checked]
  exact file.result

end M0.FileChecks
