import M0.Code.Elf
import MachCSL.Binary.Embed

/-! The fixed-layout artifact proof can run without a DTB. A selected
file is always required. The launch proofs require a tree in either case. -/
namespace M0.Inputs
open Lean MachCSL

def defaultTree := ".lake/m0/virt.dtb"

def treePath : IO System.FilePath := do
  return (← IO.getEnv "M0_ARGS_DTB").getD defaultTree

elab "selected_tree%" : term => do
  let path ← treePath
  if ← path.pathExists then
    return mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``File) (← MachCSL.Binary.embed path)
  if (← IO.getEnv "M0_ARGS_DTB").isSome then throwError "Missing selected DTB at {path}"
  return mkApp (mkConst ``Option.none [.zero]) (mkConst ``File)

def tree : Option File := selected_tree%

/-- Only the historical single-hart checks use the fixed reference tree. -/
elab "reference_tree%" : term => do
  if (← treePath) == defaultTree then return mkConst ``tree
  return mkApp (mkConst ``Option.none [.zero]) (mkConst ``File)

elab "required_tree%" : term => do
  if tree.isNone then throwError "Provide .lake/m0/virt.dtb or set M0_ARGS_DTB"
  Elab.Term.elabTerm (← `(M0.Inputs.tree.get (by decide +kernel))) none

end M0.Inputs
