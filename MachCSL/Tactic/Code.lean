import MachCSL.Binary.Text
import Lean

/-! Elaborate executable byte ranges into closed, proof-carrying rows.
Kernel reduction selects operands from the actual Sail decoder. The emitted
terms must still typecheck independently, including both decode equations. -/

namespace MachCSL.Tactic
open Lean Meta Elab Term Binary LeanRV64D LeanRV64D.Functions

def closedWHNF (e : Lean.Expr) : MetaM Lean.Expr := do
  let .ok v := Kernel.whnf (← getEnv) {} e
    | throwError "could not reduce closed binary expression {e}"
  return v

def closedNat (e : Lean.Expr) : MetaM Nat := do
  let some n := (← closedWHNF e).rawNatLit? | throwError "expected a constant numeral in {e}"
  return n

/-- Keep proof terms from the Sail implementation out of the operand literals. -/
def operands (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← withTransparency .all <| reduce e
  Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``BitVec.ofFin 2 then
      let w ← closedNat t.getAppArgs[0]!
      let n ← closedNat (← mkAppM ``BitVec.toNat #[t])
      return .done (toExpr (BitVec.ofNat w n))
    return .continue)

/-- Supply only definitional equality proofs. The kernel checks all expected
types when the surrounding declaration is added. -/
def closeEqs (e : Lean.Expr) (count : Nat) : MetaM Lean.Expr := do
  let mut result := e
  for _ in [:count] do
    let ty ← whnf (← inferType result)
    let some (_, _, rhs) := (← whnf ty.bindingDomain!).eq?
      | throwError "expected an equality in {ty}"
    result := mkApp result (← mkEqRefl rhs)
  return result

def rowOfWord (n : Nat) : MetaM Lean.Expr := do
  let w := toExpr (BitVec.ofNat 32 n)
  let parsed ← closedWHNF (mkApp (mkConst ``decodeWord) w)
  unless parsed.isAppOf ``Option.some do throwError "Sail did not decode word {n}"
  let op ← operands (mkApp (mkConst ``classify) parsed.appArg!)
  if n % 4 == 3 then
    closeEqs (mkApp2 (mkConst ``base) w op) 4
  else
    let m := mkApp (mkConst ``ext_decode_compressed) (toExpr (BitVec.ofNat 16 n))
    let res ← closedWHNF (← mkAppM ``runRead #[mkConst ``drefM, m])
    unless res.isAppOf ``Option.some do throwError "missing compressed instruction"
    let raw ← operands (← mkAppM ``Prod.fst #[res.appArg!])
    closeEqs (mkApp3 (mkConst ``short) w raw op) 5

def wordAt (cache : Lean.Expr) (pc : Nat) : MetaM Nat := do
  let opt ← closedWHNF (mkApp2 (mkConst ``lookup) cache (mkRawNatLit pc))
  unless opt.isAppOf ``Option.some do throwError "missing fetch window at PC {pc}"
  closedNat opt.appArg!

def address (t : Syntax) : TermElabM Nat := do
  let pc ← elabTermEnsuringType t (some (mkApp (mkConst ``BitVec) (mkRawNatLit 64)))
  synthesizeSyntheticMVarsNoPostponing
  closedNat (← mkAppM ``BitVec.toNat #[← instantiateMVars pc])

def rangeRows (cache : Lean.Expr) (first stop : Nat) : MetaM (Array (Nat × Lean.Expr)) := do
  unless first < stop && first % 2 == 0 do throwError "invalid PC range [{first}, {stop})"
  let mut xs := #[]
  let mut pc := first
  for _ in [:(stop - first) / 2] do
    if pc ≥ stop then break
    let word ← wordAt cache pc
    let row ← rowOfWord word
    xs := xs.push (pc, row)
    pc := pc + if word % 4 == 3 then 4 else 2
  unless pc == stop do throwError "range ends inside an instruction at PC {stop}"
  return xs

def ranges (cache : Syntax) (starts ends : Array Syntax) : TermElabM (Array (Nat × Lean.Expr)) := do
  let c ← elabTermEnsuringType cache (some (mkConst ``Snapshot))
  let mut xs := #[]
  for lo in starts, hi in ends do
    xs := xs ++ (← rangeRows c (← address lo) (← address hi))
  return xs

def spans (c : Syntax) (ts : Array Syntax) : TermElabM (Array (Nat × Lean.Expr)) := do
  unless ts.size % 2 == 0 do throwError "expected pairs of start and stop PCs"
  let ids := Array.range (ts.size / 2)
  ranges c (ids.map (fun i => ts[2 * i]!)) (ids.map (fun i => ts[2 * i+1]!))

elab "rv_rows% " c:ident "[" lo:term "," hi:term "]" : term => do
  let xs ← ranges c #[lo] #[hi]
  mkListLit (mkConst ``Row) (xs.toList.map Prod.snd)

elab "rv_code% " c:ident "[" args:term,+ "]" : term => do
  let xs ← spans c (args.getElems.map TSyntax.raw)
  let ps ← xs.toList.mapM fun (pc, row) => mkAppM ``Prod.mk #[toExpr (BitVec.ofNat 64 pc), row]
  mkListLit (← inferType ps.head!) ps

elab "rv_row% " c:ident "[" pc:term "]" : term => do
  let cache ← elabTermEnsuringType c (some (mkConst ``Snapshot))
  rowOfWord (← wordAt cache (← address pc))

end MachCSL.Tactic
