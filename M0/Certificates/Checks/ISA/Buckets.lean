import M0.Certificates.Checks.Reads
import MachCSL.Tactic.Code

/-! Index observations once, after resolving all linker symbols. Relocating an
ELF literal changes its lookup bucket. The symbolic run checks the lookup
results, and Probe.accepts checks every proposed read against the image. -/
namespace M0.Runtime.Reloc.Pattern.ISA

open Lean Meta Elab Term MachCSL.Tactic in
elab "isa_reads% " index:ident "[" items:term,+ "]" : term => do
  let ty := Lean.mkConst ``Probe
  let hash ← elabTermEnsuringType index (some (← mkArrow (Lean.mkConst ``Arg) (Lean.mkConst ``Nat)))
  let mut bins : Array (List Lean.Expr) := Array.replicate 64 []
  for item in items.getElems do
    let probe ← elabTermEnsuringType item (some ty)
    synthesizeSyntheticMVarsNoPostponing
    let probe ← instantiateMVars probe
    let i ← closedNat (mkApp hash (mkApp (Lean.mkConst ``Probe.addr) probe))
    if h : i < bins.size then
      bins := bins.set i (probe :: bins[i])
    else
      throwErrorAt item "ISA read bucket {i} is outside the lookup table"
  let buckets ← bins.toList.mapM fun xs => mkListLit ty xs.reverse
  let table ← mkListLit (mkApp (Lean.mkConst ``List [.zero]) ty) buckets
  mkAppM ``Footprint.mk #[hash, table]

end M0.Runtime.Reloc.Pattern.ISA
