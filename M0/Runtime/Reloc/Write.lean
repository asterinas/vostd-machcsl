import M0.Runtime.Reloc.Access

/-! A symbolic store is confined to the writable stack bytes. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [w : Stack.Window]

def put (d : Data) (cs : Cells) (op : Store) (a v : Value) : Option Cells :=
  match a with
  | .lit va =>
    if legal va op.width Stack.localBank = true ∧ inStack va op.width = true ∧
        (List.range op.width).all (fun j => d.writable (offset va+j)) = true then
      some ((Cell.mk (offset va) op.width v).put cs)
    else none
  | _ => none

variable {d : Data} {e : Env} {st : Bytes} {cs cs' : Cells} {frame : Bytes → Memory} {bank : RamBank}

theorem Backing.store (h : Backing e d bank frame) (mem : Match e st cs)
    {op : Store} {a v : Value} (ok : put d cs op a v = some cs') :
    legal (a.eval e) op.width bank = true ∧
    ∃ t x, access (physical (a.eval e)) op.width (some (op.value (v.eval e))) (frame st) =
      some (x,frame t) ∧ Match e t cs' ∧ Allows d st t := by
  cases a with
  | reg | ptr => cases ok
  | lit va =>
    rw [put] at ok
    split at ok
    case isFalse => cases ok
    rename_i guard
    obtain ⟨valid,hit,permit⟩ := guard
    cases ok
    let c := Cell.mk (offset va) op.width v
    refine ⟨h.legalAt valid,c.apply e st,read st (offset va) op.width,?_,mem.put c,?_⟩
    · rw [storeValue]
      exact h.stack st va op.width (some _) (by cases op <;> decide) valid hit
    intro j hj
    change write st (offset va) op.width _ j = _
    rw [write,ite_eq_right]
    intro inside
    have allowed := List.all_eq_true.mp permit (j-offset va) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le inside.1,hj] at allowed
    cases allowed

end M0.Runtime.Reloc
