import M0.Certificates.Family.Queries.ISARecords.Proof
import M0.Certificates.Family.Queries.ByteScan.Link

/-! The ISA table and a CPU's current token may change independently.
The three live registers identify the row, byte count and token length. -/
namespace M0.Runtime.Reloc.Family.Queries.ISARecords
open MachCSL ByteScan

structure Cursor where
  len : PAddr
  ptr : PAddr
  left : PAddr

def inferCursor (r : Regs) : Option Cursor := do
  let len ← (r.get 19).literal
  let ptr ← (r.get 23).literal
  let left ← (r.get 24).literal
  return ⟨len,ptr,left⟩

variable [Stack.Window]

def apply (d : Data) (pc : PAddr) (s : Model) (c : Cursor) (fuel : Nat) :
    Option (Nat × Cut) :=
  if pc = start ∧ s.regs 19 = .lit c.len ∧ s.regs 23 = .lit c.ptr ∧ s.regs 24 = .lit c.left then
    (search (fetchSize d s.cells) c.len fuel c.ptr c.left).map fun ans =>
      (ans.blocks,Cut.freeze ans.pc (ans.finish s c.len))
  else none

theorem sound {h : Mask} {d : Data} {pc : PAddr} {s : Model} {c : Cursor} {n fuel : Nat} {q : Cut}
    (ok : apply d pc s c fuel = some (n,q)) :
    Family.advance h d (Cut.freeze pc s) n = some q := by
  unfold apply at ok
  split at ok <;> try contradiction
  rename_i ready
  obtain ⟨rfl,len,ptr,left⟩ := ready
  obtain ⟨ans,read,ok⟩ := Option.map_eq_some_iff.mp ok
  have path := run (h := h) s c.len c.ptr c.left (s.regs 10) read
  have same : frame s c.len c.ptr c.left (s.regs 10) = s := by
    rw [frame,preserve len,preserve ptr,preserve left,preserve (r := s.regs) (i := 10) rfl]
  rw [same] at path
  cases ok
  rw [Family.advance,Cut.thaw]
  exact congrArg (Option.map fun x => Cut.freeze x.1 x.2) path

def rule (h : Mask) (d : Data) (fuel : Nat := 64) : Segments.Rule h d where
  apply pc s := (inferCursor s.regs).bind (fun c => apply d pc s c fuel)
  sound := by
    intro pc s n q ok
    obtain ⟨c,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact sound ok

end M0.Runtime.Reloc.Family.Queries.ISARecords
