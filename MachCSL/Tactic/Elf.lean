import MachCSL.Tactic.Code

/-! Construct certified rows straight from a loaded ELF. The checked-in
range cache is optional. Both paths end in the same Sail decode proofs. -/

namespace MachCSL.Binary
open LeanRV64D LeanRV64D.Functions

theorem Row.decodeWord_eq (i : Row) : decodeWord i.word = some i.op.ast := by
  obtain ⟨w, op, rvc, hwf, he, hd⟩ := i
  cases rvc with
  | false =>
    change _ ∧ _ at hd
    simp [decodeWord, he, hd.1]
  | true =>
    simp only [ite_true] at hd
    obtain ⟨raw, hm, _, hx⟩ := hd
    simp [decodeWord, he, hm, hx]
    rfl

theorem Image.decodeAt_sound (img : Image) (pc pa : Nat) (i : Row)
    (he : pc % 2 = 0) (ht : img.physical? pc = some pa) (hw : img.word pa = i.word) :
    img.decodeAt pc = some i.op.ast := by
  simp [decodeAt, guard, he, ht, hw, i.decodeWord_eq]

end MachCSL.Binary

namespace MachCSL.Tactic
open Lean Meta Elab Term Binary

def liveWord (img : Lean.Expr) (pc : Nat) : MetaM Nat := do
  let opt ← closedWHNF (mkApp2 (mkConst ``Image.physical?) img (mkRawNatLit pc))
  unless opt.isAppOf ``Option.some do throwError "no executable ELF window at PC {pc}"
  let pa ← closedNat opt.appArg!
  let w := mkApp2 (mkConst ``Image.word) img (mkRawNatLit pa)
  closedNat (← mkAppM ``BitVec.toNat #[w])

elab "elf_rows% " img:ident "[" lo:term "," hi:term "]" : term => do
  let source ← elabTermEnsuringType img (some (mkConst ``Image))
  let first ← address lo
  let stop ← address hi
  unless first < stop && first % 2 == 0 do throwError "invalid ELF instruction range"
  let mut pc := first
  let mut rows := #[]
  for _ in [:(stop - first) / 2] do
    if pc ≥ stop then break
    let n ← liveWord source pc
    rows := rows.push (← rowOfWord n)
    pc := pc + if n % 4 == 3 then 4 else 2
  unless pc == stop do throwError "range ends inside an instruction at PC {stop}"
  mkListLit (mkConst ``Row) rows.toList

end MachCSL.Tactic
