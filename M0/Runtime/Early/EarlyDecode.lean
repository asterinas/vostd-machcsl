import M0.Runtime.Early.EarlyCheck

/-! Connect the FDT path checker to Sail-derived operands. The selector
only proposes an action. Site.decoded enforces exact agreement with the
expanded Sail AST, and Site.fetch checks the bootstrap mapping domain. -/

namespace M0.Early
open MachCSL LeanRV64D M0.Bare M0.Mapped

def selectAction (op : Bare.Op) : Option Act :=
  match op.ast with
  | .LOAD (k, .Regidx s, .Regidx d, u, n) => do
    let l ← match u, n with
      | false, 1 => some Load.lb
      | true, 1 => some .lbu
      | false, 2 => some .lh
      | true, 2 => some .lhu
      | false, 4 => some .lw
      | true, 4 => some .lwu
      | false, 8 => some .ld
      | _, _ => none
    return .load l d s k
  | .STORE (k, .Regidx t, .Regidx s, n) => do
    let l ← match n with
      | 1 => some Store.sb
      | 2 => some .sh
      | 4 => some .sw
      | 8 => some .sd
      | _ => none
    return .store l s t k
  | .JAL (k, .Regidx d) => some (.jump d k)
  | .RTYPE (.Regidx t, .Regidx s, .Regidx d, .SRL) => some (.alu d (.srl s t))
  | .RTYPE (.Regidx t, .Regidx s, .Regidx d, .SLTU) => some (.alu d (.sltu s t))
  | .ITYPE (k, .Regidx s, .Regidx d, .SLTIU) => some (.alu d (.sltiu s k))
  | .ITYPE (k, .Regidx s, .Regidx d, .XORI) => some (.alu d (.xori s k))
  | .ADDIW (k, .Regidx s, .Regidx d) => some (.alu d (.addiw s k))
  | .SHIFTIWOP (k, .Regidx s, .Regidx d, .SLLIW) => some (.alu d (.slliw s k))
  | .SHIFTIWOP (k, .Regidx s, .Regidx d, .SRLIW) => some (.alu d (.srliw s k))
  | .SHIFTIOP (k, .Regidx s, .Regidx d, .SRAI) => some (.alu d (.srai s k))
  | .RTYPEW (.Regidx t, .Regidx s, .Regidx d, .ADDW) => some (.alu d (.addw s t))
  | .RTYPEW (.Regidx t, .Regidx s, .Regidx d, .SUBW) => some (.alu d (.subw s t))
  | .RTYPEW (.Regidx t, .Regidx s, .Regidx d, .SLLW) => some (.alu d (.sllw s t))
  | .MUL (.Regidx t, .Regidx s, .Regidx d, m) =>
    match m.result_part, m.signed_rs1, m.signed_rs2 with
    | .Low, .Signed, .Signed => some (.alu d (.mul s t))
    | .High, .Unsigned, .Unsigned => some (.alu d (.mulhu s t))
    | _, _, _ => none
  | _ =>
    match (recover op).val with
    | .simple (.explicit _) => none
    | a => some (.core a)

open Lean Meta Elab Term MachCSL.Tactic in
elab "rv_sites% " c:ident "[" args:term,+ "]" : term => do
  let xs ← spans c (args.getElems.map TSyntax.raw)
  let sites ← xs.toList.mapM fun (pc, row) => do
    let addr := toExpr (BitVec.ofNat 64 pc)
    let opt ← closedWHNF (mkApp (mkConst ``selectAction) (mkApp (mkConst ``Binary.Row.op) row))
    unless opt.isAppOf ``Option.some do throwError "unsupported FDT operation at PC {pc}"
    let act ← operands opt.appArg!
    let partialSite ← closeEqs (mkApp3 (mkConst ``site) addr act row) 1
    let valid ← mkDecideProof (← mkAppM ``fetchOK #[addr])
    return mkApp partialSite valid
  mkListLit (mkConst ``Site) sites

end M0.Early
