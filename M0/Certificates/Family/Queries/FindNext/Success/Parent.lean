import M0.Certificates.Family.Queries.FindNext.Success.Spec

/-! A matched node stores the parent property slice in its returned
descriptor. A later reg() lookup reads this slice to recover inherited
cell counts. Reuse the two symbolic words from the opening after proving
that every intervening sibling restores them. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Pattern (Arg Params)
open Pattern.ISA (Snapshot)

set_option maxHeartbeats 3400000
set_option maxRecDepth 65536

private def resolved (rd : Reg) : Arg → Arg
  | .reg _ => .reg rd
  | a => a

private theorem resolved_eq {rd : Reg} {a : Arg} {p : Params} {σ : Regs}
    (live : a.eval p = σ rd) :
    Substitution.value σ ((resolved rd a).eval p) = σ rd := by
  cases a <;> first | rfl | exact live

variable [Stack.Window]

/-- Restore only the two parent fields. Unknown values remain fresh
registers, unrelated to placeholders used in the saved caller frame. -/
def rooted (opening : Snapshot) (w : Window) (shelf : Shelf) : Snapshot :=
  let x := enter w shelf
  {x with regs := List.ofFn fun i : Fin 32 =>
    let rd := BitVec.ofFin i
    if rd = 19 ∨ rd = 26 then resolved rd (opening.state.regs rd)
    else x.state.regs rd}

omit [Stack.Window] in
private theorem readTable (f : Reg → Arg) (rd : Reg) :
    ((List.ofFn (fun i : Fin 32 => f (BitVec.ofFin i)))[rd.toNat]?).getD (.literal 0) = f rd := by
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact rd.isLt),
    List.getElem_ofFn,Option.getD_some]
  rfl

private theorem seedArg (w : Window) (shelf : Shelf) (i : Reg) :
    (enter w shelf).state.regs i = Arg.const ((seed w.stack w.cursor w.out w.key 0 0).regs i) :=
  readTable (fun d => Arg.const ((seed w.stack w.cursor w.out w.key 0 0).regs d)) i

private theorem rootedArg (opening : Snapshot) (w : Window) (shelf : Shelf) (i : Reg) :
    (rooted opening w shelf).state.regs i =
      if i = 19 ∨ i = 26 then resolved i (opening.state.regs i)
      else (enter w shelf).state.regs i :=
  readTable (fun rd => if rd = 19 ∨ rd = 26 then resolved rd (opening.state.regs rd)
    else (enter w shelf).state.regs rd) i

private theorem value19 (w : Window) (shelf : Shelf) :
    (enter w shelf).state.regs 19 = .reg 19 :=
  (seedArg w shelf 19).trans (by kernel_rfl)

private theorem value26 (w : Window) (shelf : Shelf) :
    (enter w shelf).state.regs 26 = .reg 26 :=
  (seedArg w shelf 26).trans (by kernel_rfl)

omit [Stack.Window] in
private theorem restored {root old updated : Pattern.Bank} {p : Params} {σ : Regs}
    (prior : old 19 = .reg 19) (size : old 26 = .reg 26)
    (read : ∀ rd, updated rd = if rd = 19 ∨ rd = 26 then resolved rd (root rd) else old rd)
    (a : (root 19).eval p = σ 19) (b : (root 26).eval p = σ 26) :
    Substitution.regs σ (updated.eval p) = Substitution.regs σ (old.eval p) := by
  funext rd
  change Substitution.value σ ((updated rd).eval p) = Substitution.value σ ((old rd).eval p)
  rw [read]
  split
  · rename_i slot
    rcases slot with rfl | rfl
    · rw [prior]
      exact resolved_eq a
    · rw [size]
      exact resolved_eq b
  rfl

omit [Stack.Window] in
private theorem applyRegs {p : Params} {σ : Regs} {x y : Snapshot}
    (same : x.cells = y.cells)
    (regs : Substitution.regs σ (x.state.regs.eval p) = Substitution.regs σ (y.state.regs.eval p)) :
    Substitution.model σ (x.state.eval p) = Substitution.model σ (y.state.eval p) := by
  unfold Substitution.model Pattern.State.eval
  rw [regs, show x.state.cells = y.state.cells from same]

theorem rooted_eq {opening : Snapshot} {p : Params} {r : Regs}
    (w : Window) (shelf : Shelf) (names : Regs)
    (same : parentSlice r = parentSlice (opening.state.eval p).regs) :
    Substitution.model (bind r names) ((rooted opening w shelf).state.eval p) =
      Substitution.model (bind r names) ((enter w shelf).state.eval p) := by
  have a : (opening.state.regs 19).eval p = bind r names 19 :=
    (show (opening.state.regs 19).eval p = r.get 19 from congrArg Prod.fst same.symm).trans
      (by kernel_rfl)
  have b : (opening.state.regs 26).eval p = bind r names 26 :=
    (show (opening.state.regs 26).eval p = r.get 26 from congrArg Prod.snd same.symm).trans
      (by kernel_rfl)
  have h := restored (value19 w shelf) (value26 w shelf) (rootedArg opening w shelf) a b
  exact applyRegs (x:=rooted opening w shelf) (y:=enter w shelf) (p:=p) (σ:=bind r names) rfl h

def Stage.fromSeed (s : Stage) (q : Snapshot) : Piece :=
  ⟨q,s.final,s.buckets,none⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
