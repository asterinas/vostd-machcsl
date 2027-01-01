import M0.DeviceTree.Format.Find

/-! Source-level model of fdt 0.1.5 FdtNode::properties and a fully
consumed FdtNode::children, src/node.rs lines 53–124. Both reuse the
checked token stream. The child iterator calls skip_current_node before
yielding each child. No later consumer is modeled by this file. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

namespace Library

variable {s : Scope} {xs ts : List Token} {target : Name} {v : Visit} {g : Gap}
  {doc : Document} {fill : Fill} {leading : Bool} {r : Report} {o : Outcome}

variable {name key : Name} {field : Field} {nodes : List Node} {bad : Option Gap}
  {inner rest : List Token}

/-- The property iterator ignores every run of NOPs before another
property and stops at the first non-property token. -/
def properties : List Token → List (Name × Field)
  | ⟨_,.nop⟩ :: ts => properties ts
  | ⟨_,.property key field⟩ :: ts => (key,field) :: properties ts
  | _ => []

/-- The existing resource walk accumulates properties by consing. -/
def enter (name : Name) (xs : List Token) : Node := ⟨name,(properties xs).reverse⟩

theorem properties_append (body : Body s xs) (tail : List Token) :
    properties (xs ++ tail) = properties xs := by
  induction body with
  | close | child => rfl
  | nop _ ih => exact ih
  | property _ _ ih => simp [properties,ih]

theorem properties_strip (xs : List Token) : properties (strip xs) = properties xs := by
  induction xs with
  | nil => rfl
  | cons tok xs ih =>
    obtain ⟨pos,sym⟩ := tok
    unfold strip at *
    cases sym <;> simp [List.filter_cons,keep,properties,ih]

inductive Mode where
  | initial
  | fields
  | children

def Mode.padded : Mode → Mode
  | .initial => .initial
  | _ => .children

/-- Full consumption either completes, stops at an unexpected further
property, or encounters a failed assertion inside a child's skip.
The last case forgets any children already yielded before the diagnostic. -/
inductive Batch where
  | complete (nodes : List Node)
  | stopped (property : Nat)
  | unexpected (g : Gap)
  | incomplete

def Batch.push (node : Node) : Batch → Batch
  | .complete ns => .complete (node::ns)
  | other => other

def collect : Nat → Mode → List Token → Batch
  | 0,_,_ => .incomplete
  | _+1,_,[] => .incomplete
  | _+1,_,⟨_,.leave⟩ :: _ => .complete []
  | n+1,m,⟨_,.nop⟩ :: ts => collect n m.padded ts
  | n+1,m,⟨j,.property _ _⟩ :: ts =>
    match m with
    | .children => .stopped j
    | _ => collect n .fields ts
  | n+1,_,⟨_,.enter name⟩ :: ts =>
    match skip 0 ts with
    | .returned after => (collect n .children after).push (enter name ts)
    | .unexpected g => .unexpected g
    | .incomplete => .incomplete

/-- The leading property loop has ended when a NOP follows an already
consumed property. A new property at that point ends the child iterator. -/
def interruption : Mode → List Token → Option Nat
  | m,⟨_,.nop⟩ :: ts => interruption m.padded ts
  | m,⟨j,.property _ _⟩ :: ts =>
    match m with
    | .children => some j
    | _ => interruption .fields ts
  | _,_ => none

private theorem uninterrupted (body : Body s xs) (after : s.children ≠ []) (m : Mode) :
    interruption m xs = none := by
  induction body generalizing m with
  | close | child => rfl
  | nop _ ih => exact ih after m.padded
  | property allowed _ _ =>
    exact False.elim (after (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp allowed).1).1))

/-- Immediate children in source order. The diagnostic field records
only interior gaps in their bodies. NOPs between them are harmless here. -/
inductive Inventory : List Token → List Node → Option Gap → Prop where
  | close {pos : Nat} : Inventory [⟨pos,.leave⟩] [] none
  | nop {pos : Nat} {ts nodes bad} (tail : Inventory ts nodes bad) :
      Inventory (⟨pos,.nop⟩::ts) nodes bad
  | property {pos : Nat} {key field ts nodes bad} (tail : Inventory ts nodes bad) :
      Inventory (⟨pos,.property key field⟩::ts) nodes bad
  | child {pos : Nat} {name inner rest nodes bad}
      (body : Body {} inner) (tail : Inventory rest nodes bad)
      (ready : interruption .children rest = none) :
      Inventory (⟨pos,.enter name⟩ :: (inner ++ rest)) (enter name inner :: nodes)
        ((firstGap inner).or bad)

theorem inventory (body : Body s xs) : ∃ nodes bad, Inventory xs nodes bad := by
  induction body with
  | close => exact ⟨_,_,.close⟩
  | nop _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.nop tail⟩
  | property _ _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.property tail⟩
  | child _ body more _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.child body tail (uninterrupted more (by simp [Scope.addChild]) _)⟩

def answer (nodes : List Node) (interrupted : Option Nat) (bad : Option Gap) : Batch :=
  match interrupted,bad with
  | some j,_ => .stopped j
  | none,some g => .unexpected g
  | none,none => .complete nodes

/-- A closed expression for every grammatical body. Nested skips and
the initial contiguous property loop have separate failure conditions. -/
theorem Inventory.result (inv : Inventory xs nodes bad) (m : Mode) (room : xs.length ≤ n)
    (suffix : List Token) :
    collect n m (xs ++ suffix) = answer nodes (interruption m xs) bad := by
  induction inv generalizing n m with
  | close => cases n with
    | zero => simp at room
    | succ => rfl
  | nop _ ih =>
    rw [List.length_cons] at room
    cases n with
    | zero => omega
    | succ => exact ih m.padded (by omega)
  | property _ ih =>
    rw [List.length_cons] at room
    cases n with
    | zero => omega
    | succ =>
      cases m with
      | children => rfl
      | initial | fields => exact ih .fields (by omega)
  | @child pos name inner rest nodes bad body tail ready ih =>
    rw [List.length_cons,List.length_append] at room
    cases n with
    | zero => omega
    | succ n =>
      rw [List.cons_append,List.append_assoc,collect,skip_append body]
      cases h : firstGap inner with
      | some => rfl
      | none =>
        simp only [afterClose,ih (n:=n) .children (by omega),ready,enter,properties_append body]
        cases bad <;> rfl

theorem Inventory.complete_iff (inv : Inventory xs nodes bad) (m : Mode)
    (room : xs.length ≤ n) {actual : List Node} {suffix : List Token} :
    collect n m (xs ++ suffix) = .complete actual ↔
      interruption m xs = none ∧ bad = none ∧ nodes = actual := by
  rw [inv.result m room suffix]
  cases interruption m xs <;> cases bad <;> simp [answer]

private theorem after_nop (clean : firstGap (⟨j,.nop⟩ :: xs) = none) (m : Mode) :
    interruption m (⟨j,.nop⟩ :: xs) = none ∧ firstGap xs = none := by
  induction xs generalizing j m with
  | nil => exact ⟨rfl,rfl⟩
  | cons tok ts ih =>
    obtain ⟨p,sym⟩ := tok
    cases sym with
    | enter | property => cases clean
    | leave => exact ⟨rfl,clean⟩
    | nop => exact ⟨(ih (j := p) clean m.padded).1,clean⟩

/-- A successful whole-node skip is sufficient for both child loops.
The converse fails at a NOP between two direct children. -/
theorem Inventory.skippable (inv : Inventory xs nodes bad) (clean : firstGap xs = none) :
    interruption .initial xs = none ∧ interruption .fields xs = none ∧ bad = none := by
  induction inv with
  | close => exact ⟨rfl,rfl,rfl⟩
  | nop _ ih =>
    obtain ⟨first,tail⟩ := after_nop clean .initial
    exact ⟨first,(after_nop clean .fields).1,(ih tail).2.2⟩
  | property _ ih =>
    obtain ⟨_,fields,gap⟩ := ih clean
    exact ⟨fields,fields,gap⟩
  | child body tail ready ih =>
    obtain ⟨a,b⟩ := noGap_child body clean
    rw [a,(ih b).2.2]
    exact ⟨rfl,rfl,rfl⟩

def viewAt (doc : Document) (j : Nat) : Option (Node × Batch) := do
  let ⟨_,.enter name⟩ :: ts := doc.tokens.dropWhile (fun t => decide (t.pos < j)) | none
  return (enter name ts,collect ts.length .initial ts)

/-- Evaluate these two iterators at the node returned by a direct
root component lookup, before alias fallback. -/
def inspect (doc : Document) (target : String) : Option (Node × Batch) := do
  let .found j := (direct doc.hdr (ascii target) doc.tokens).outcome | none
  viewAt doc j

end Library

end M0.Runtime.Fdt.Format
