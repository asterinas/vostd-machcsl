import M0.Certificates.Family.Queries.Property.Utf8

/-! Split a long SoC traversal without an execution trace for the
target DTB. The last field of a node determines the proposed cursor and
both saved slices. Each side checks the complete register and stack state. -/
namespace M0.Runtime.Reloc.Family.Queries.Property.Sweep
open MachCSL Pattern

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

local instance : Stack.Window := Stack.Window.deep

/-- The two lookups save their cursors in different stack slots.
The parent key is read from the actual strings table. -/
def prepare (dt : File) (second : Bool) (frame : Cut) : Cut :=
  let key := ((names dt).bind (·.positions)).map (·.fields.getLast!.key.pos)
  {frame with cells := frame.cells.map fun c =>
    if c.pos == 26968 then {c with value := .ptr (BitVec.ofNat 64 (key.getD 0))}
    else if second && c.pos == 27720 then {c with value := .lit 4}
    else if second && c.pos == 27712 then
      {c with value := .ptr (BitVec.ofNat 64 (Fdt.word dt 8 + Fdt.word dt 36 - 4))}
    else c}

def boundary (dt : File) (second : Bool) (frame : Cut) (xs : List Sibling) : Cut :=
  let last := xs.getLast!.fields.getLast!
  let off := last.value.off
  let len := last.value.len
  let stop := off + Fdt.align4 len + 4
  let word (n : Nat) := BitVec.ofNat 64 n
  let cursor := Value.ptr (word stop)
  let left := Value.lit (word (Fdt.word dt 8 + Fdt.word dt 36 - stop))
  let update (c : Cell) :=
    let v := match c.pos with
      | 27720 => if second then c.value else left
      | 27712 => if second then c.value else cursor
      | 27840 => if second then left else c.value
      | 27832 => if second then cursor else c.value
      | 26912 | 26768 => .lit (word len)
      | 26904 | 26760 => .ptr (word off)
      | 26896 | 26800 => .lit (word last.key.bytes.length)
      | 26792 => .ptr (word last.key.pos)
      | _ => c.value
    {c with value := v}
  {frame with
    regs := (frame.regs.set 10 left).set 11 cursor
    cells := frame.cells.map update}

open Utf8

def chain (img : Image) (dt : File) : Bool → List Sibling → Option Cut → Option Cut
  | _, [], c => c
  | descend, s::ss, c =>
    let one := (direct img dt (s.enter descend)).seq (group img dt (s.fields.map PropertyInfo.key))
    chain img dt false ss (c.bind one.apply)

variable {img : Image} {dt : File} {xs : List Sibling} {b : Bool} {c : Option Cut}
  {post : Cut → Bool}

private theorem chain_eq :
    (chain img dt b xs c).bind (direct img dt 18).apply =
      (c.bind (siblings img dt b xs).apply).bind (direct img dt 18).apply := by
  induction xs generalizing b c with
  | nil =>
    cases c with
    | none => rfl
    | some t =>
      simp only [chain,siblings,direct,Segments.direct,Option.bind_some,Segments.advance_eq]
      exact advance_split _ _ t 0 18
  | cons s ss ih =>
    rw [chain,ih]
    simp only [siblings,Plan.seq,Option.bind_assoc]

theorem beginAt {x : Names} {start : Option Cut}
    (has : x.positions.isSome = true)
    (ok : let p := x.positions.get has
          let first := start.bind (groupAt 26864 img dt (p.fields.map PropertyInfo.key)).apply
          ((chain img dt true p.siblings first).bind (direct img dt 18).apply).any post = true) :
    (start.bind (suffixOf img dt x).apply).any post = true := by
  simp only [chain_eq] at ok
  unfold suffixOf
  split
  · rename_i h
    rw [h] at has
    contradiction
  rename_i p h
  have eq : x.positions.get has = p := by simp [h]
  rw [eq] at ok
  cases start <;> exact ok

private theorem append (ys : List Sibling) (ne : xs ≠ []) :
    chain img dt b (xs ++ ys) c =
      chain img dt false ys (chain img dt b xs c) := by
  induction xs generalizing b c with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.cons_append,chain,chain]
    by_cases e : ts = []
    · subst ts
      rfl
    exact ih e

theorem splitAt (n : Nat) (second : Bool) (frame : Cut) (fit : 0 < n ∧ n < xs.length)
    (left : (chain img dt b (xs.take n) c).any (ISA.same (boundary dt second frame (xs.take n))) = true)
    (right : ((chain img dt false (xs.drop n) (some (boundary dt second frame (xs.take n)))).bind
      (direct img dt 18).apply).any post = true) :
    ((chain img dt b xs c).bind (direct img dt 18).apply).any post = true := by
  have ne : xs.take n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take,List.length_nil] at this
    omega
  obtain ⟨u,hit,eq⟩ := (Option.any_eq_true _ _).mp left
  have cut := append (img := img) (dt := dt) (b := b) (c := c) (xs.drop n) ne
  rw [List.take_append_drop,hit,← ISA.same_eq eq] at cut
  rw [cut]
  exact right

end M0.Runtime.Reloc.Family.Queries.Property.Sweep
