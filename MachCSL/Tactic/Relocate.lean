import MachCSL.Tactic.Code

/-! Decode bytes at a linked symbol and assign the resulting rows to
relative PCs at an arbitrary destination. A path at that destination still
requires codeOK, fetch ownership and a proof for each PC-relative jump. -/
namespace MachCSL.Tactic
open Lean Meta Elab Term Binary

elab "rv_reloc% " c:ident "(" src:term " => " dst:term ")" "[" args:term,+ "]" : term => do
  let cache ← elabTermEnsuringType c (some (mkConst ``Snapshot))
  let base ← address src
  let newBase ← elabTermEnsuringType dst (some (mkApp (mkConst ``BitVec) (mkRawNatLit 64)))
  let ts := args.getElems
  unless ts.size % 2 == 0 do throwError "expected pairs of start and stop offsets"
  let mut rows := #[]
  for i in [:ts.size / 2] do
    let start := base + (← address ts[2 * i]!)
    let stop := base + (← address ts[2 * i + 1]!)
    unless stop ≤ 2^64 do throwError "linked interval overflows the address space"
    for (pc, row) in ← rangeRows cache start stop do
      let a ← if pc == base then pure newBase
        else mkAppM ``HAdd.hAdd #[newBase, toExpr (BitVec.ofNat 64 (pc - base))]
      rows := rows.push (← mkAppM ``Prod.mk #[a, row])
  mkListLit (← inferType rows[0]!) rows.toList

end MachCSL.Tactic
