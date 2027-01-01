import M0.DeviceTree.Format.Children

/-! A child iterator and the existing resource walk agree on direct
child boundaries. Only the children of /cpus enter the resource result.
Deeper descendants cannot replace a CPU node or contribute fields to it. -/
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

variable {node root parent : Node} {acc nextState : PartialTree} {tree : Tree}
  {after : List Token} {ancestors : List Node}

def finish (node : Node) (xs : List Token) : Node :=
  {node with props := (properties xs).reverse ++ node.props}

theorem finish_empty (name : Name) (xs : List Token) :
    finish ⟨name,[]⟩ xs = enter name xs := by simp [finish,enter]

private theorem finish_prop (n : Node) (name : Name) (f : Field) (pos : Nat)
    (tail : List Token) : finish n (⟨pos,.property name f⟩::tail) =
      finish {n with props := (name,f)::n.props} tail := by
  simp [finish,properties]

private theorem finish_after (before : s.children ≠ []) (body : Body s xs) :
    finish node xs = node := by
  induction body with
  | close | child => rfl
  | nop _ ih => exact ih before
  | property allowed _ _ =>
    exact False.elim (before (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp allowed).1).1))

private theorem finish_inventory (h : interruption .children xs = none) :
    finish node xs = node := by
  induction xs with
  | nil => rfl
  | cons tok ts ih =>
    obtain ⟨j,sym⟩ := tok
    cases sym with
    | leave | enter => rfl
    | property => cases h
    | nop => exact ih h

/-- The current node already has two or more ancestors. Only closing
that node can affect the resource accumulator. -/
private theorem nested_projection (body : Body s xs)
    (ok : project (xs ++ after) (node :: parent :: root :: ancestors) acc = some tree) :
    ∃ out, Fdt.close acc (finish node xs) (parent :: root :: ancestors) = some out ∧
      project after (parent :: root :: ancestors) out = some tree := by
  induction body generalizing after node parent root ancestors with
  | close =>
    exact Option.bind_eq_some_iff.mp ok
  | nop _ ih => exact ih ok
  | property _ _ ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [finish_prop]
    exact ih ok
  | @child _ pos name inner rest _ body tail sub ih =>
    rw [List.cons_append,List.append_assoc] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out,closed,ok⟩ := sub ok
    cases closed
    obtain ⟨out,close,ok⟩ := ih ok
    rw [finish_after (by simp [Scope.addChild]) tail] at close
    exact ⟨out,close,ok⟩

/-- Update the resource projection with a whole list of immediate
children in file order. The existing walk reverses it at the root. -/
def capture (acc : PartialTree) (node : Node) (children : List Node) : PartialTree :=
  if node.named "cpus" then {acc with children := children.reverse ++ acc.children}
  else acc

private theorem capture_one
    (h : Fdt.close acc node [parent,root] = some nextState) :
    nextState = capture acc parent [node] := by
  cases matchName : parent.named "cpus" <;> simp [Fdt.close,matchName] at h <;>
    cases h <;> simp [capture,matchName]

private theorem capture_more :
    capture (capture acc node [parent]) node nodes = capture acc node (parent :: nodes) := by
  unfold capture
  split <;> simp

theorem Inventory.projected (inv : Inventory xs nodes bad)
    (ok : project (xs ++ after) [node,root] acc = some tree) :
    ∃ out, Fdt.close (capture acc node nodes) (finish node xs) [root] = some out ∧
      project after [root] out = some tree := by
  induction inv generalizing node acc with
  | close =>
    have eq : capture acc node [] = acc := by unfold capture; split <;> rfl
    rw [eq]
    exact Option.bind_eq_some_iff.mp ok
  | nop _ ih => exact ih ok
  | property _ ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [finish_prop]
    exact ih ok
  | @child pos name inner rest nodes bad body children ready ih =>
    rw [List.cons_append,List.append_assoc] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out,closed,ok⟩ := nested_projection body ok
    rw [finish_empty] at closed
    rw [capture_one closed] at ok
    obtain ⟨out,close,projected⟩ := ih ok
    rw [capture_more,finish_inventory ready] at close
    exact ⟨out,close,projected⟩

def rootNode : List Token → Option Node
  | ⟨_,.nop⟩ :: rest => rootNode rest
  | ⟨_,.enter []⟩ :: rest => some (enter [] rest)
  | _ => none

private theorem root_fields (body : Body s xs)
    (ok : project xs [root] acc = some tree) : tree.root = finish root xs := by
  induction body generalizing root acc with
  | close =>
    obtain ⟨out,closed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,closed⟩ := Option.bind_eq_some_iff.mp closed
    cases closed
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rfl
  | nop _ ih => exact ih ok
  | property _ _ ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    rw [finish_prop]
    exact ih ok
  | child _ inside tail _ ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,inv⟩ := inventory inside
    obtain ⟨out,closed,more⟩ := inv.projected ok
    have result := ih more
    rw [finish_after (by simp [Scope.addChild]) tail] at result
    exact result

theorem root_agree (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree) :
    rootNode doc.tokens = some tree.root := by
  rw [valid.parse] at parsed
  have go (xs : List Token) (syntaxOk : Root xs)
      (ok : project xs [] {} = some tree) : rootNode xs = some tree.root := by
    induction syntaxOk with
    | nop _ ih => exact ih ok
    | start body =>
      have h := root_fields (root := ⟨[],[]⟩) (acc := {}) body ok
      rw [finish_empty] at h
      exact congrArg some h.symm
  exact go _ valid.syntaxOk parsed

end Library

end M0.Runtime.Fdt.Format
