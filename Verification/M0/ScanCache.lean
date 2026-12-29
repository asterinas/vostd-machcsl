import M0.Certificates.Generation.Selected

/-! Index checked ISA scans across modules. The index is only a search
hint. A hit still needs both a kernel proof about the exact scan and
the caller's checks of the entry registers and observed bytes. -/
namespace M0.FileChecks.ScanCache
open Lean Elab Command M0.Runtime.Reloc.Feature.Mixed

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private structure Entry where
  proof : Name
  index : Nat
  scan : Scan

private def same (a b : Scan) : Bool :=
  a.size == b.size && a.bias == b.bias && a.count == b.count &&
    toExpr a == toExpr b

private def insert (xs : Array Entry) (x : Entry) : Array Entry :=
  if xs.any (fun y => same x.scan y.scan) then xs else xs.push x

private initialize entries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun groups => groups.foldl (fun xs ys => ys.foldl insert xs) #[]
    addEntryFn := insert
  }

def pool [Monad m] [MonadEnv m] : m (Array Scan) := do
  return (entries.getState (← getEnv)).map Entry.scan

/-- Save only fresh observations. A consumer may have a different
number of CPUs, property ordering and status layout. -/
def record (h : Ident) (book : List Scan) : CommandElabM Unit := do
  let proof ← resolveGlobalConstNoOverload h
  for scan in book, i in [:book.length] do
    unless (entries.getState (← getEnv)).any (fun y => same scan y.scan) do
      modifyEnv (entries.addEntry · ⟨proof,i,scan⟩)

private theorem checkedAt {s : Scan} {xs : List Scan} (i : Nat)
    (old : xs.all Scan.checked = true) (hit : xs[i]? = some s) : s.checked = true :=
  List.all_eq_true.mp old s (List.mem_of_getElem? hit)

private theorem checkedCons {s : Scan} {xs : List Scan}
    (head : s.checked = true) (tail : xs.all Scan.checked = true) :
    (s :: xs).all Scan.checked = true := by
  rw [List.all_cons,head,tail,Bool.and_self]

/-- Reconstruct the proof in the current environment. The ordinary
check remains available if an imported hint cannot be used. -/
def check (book : List Scan) : CommandElabM Term := do
  let known := entries.getState (← getEnv)
  let mut result ← `(by rfl)
  let mut hits : Nat := 0
  for s in book.reverse do
    let head ← match known.find? (fun x => same x.scan s) with
      | none => `(by as_aux_lemma => kernel_rfl)
      | some x =>
        hits := hits + 1
        let h := mkCIdent x.proof
        let i := Syntax.mkNumLit (toString x.index)
        `(by
          first
          | exact checkedAt $i (And.left $h) (by kernel_rfl)
          | as_aux_lemma => kernel_rfl)
    let tail := result
    result ← `(checkedCons $head $tail)
  if hits > 0 then logInfo m!"Matching {hits} of {book.length} ISA scans against prior proofs"
  return result

end M0.FileChecks.ScanCache
