import M0.DeviceTree.Format.Names

/-! DTSpec v0.4 §5.4.2. A body ends with its own END_NODE. The first
child freezes the set of properties for that node. Padding tokens are
allowed before the root, a property, a child, or END_NODE. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

structure Scope where
  keys : List Name := []
  children : List Name := []

def Scope.allowKey (s : Scope) (key : Name) : Bool :=
  s.children.isEmpty && propertyName key && !s.keys.contains key

def Scope.allowChild (s : Scope) (name : Name) : Bool :=
  nodeName name && !s.children.contains name && !s.keys.contains name

def Scope.addKey (s : Scope) (key : Name) : Scope := {s with keys := key :: s.keys}
def Scope.addChild (s : Scope) (name : Name) : Scope := {s with children := name :: s.children}

/-- Declarative grammar starting immediately after a node name. The
child and the siblings are independent recursive subderivations. -/
inductive Body : Scope → List Token → Prop where
  | close {s : Scope} {pos : Nat} : Body s [⟨pos,.leave⟩]
  | nop {s : Scope} {pos : Nat} {ts : List Token} (tail : Body s ts) :
      Body s (⟨pos,.nop⟩ :: ts)
  | property {s : Scope} {pos : Nat} {key : Name} {field : Field} {ts : List Token}
      (allowed : s.allowKey key = true) (tail : Body (s.addKey key) ts) :
      Body s (⟨pos,.property key field⟩ :: ts)
  | child {s : Scope} {pos : Nat} {name : Name} {inside rest : List Token}
      (allowed : s.allowChild name = true) (inner : Body {} inside)
      (tail : Body (s.addChild name) rest) :
      Body s (⟨pos,.enter name⟩ :: (inside ++ rest))

inductive Root : List Token → Prop where
  | start {pos : Nat} {ts : List Token} (body : Body {} ts) :
      Root (⟨pos,.enter []⟩ :: ts)
  | nop {pos : Nat} {ts : List Token} (tail : Root ts) :
      Root (⟨pos,.nop⟩ :: ts)

/-- A single stack pass recognizing `Root`. Positions remain available for
reporting the first incompatible boundary in the library traversal. -/
inductive State where
  | initial
  | inside (current : Scope) (parents : List Scope)
  | done

def resume : List Scope → State
  | [] => .done
  | s :: parents => .inside s parents

def accepts (q : State) : List Token → Bool
  | [] => match q with
    | .done => true
    | _ => false
  | ⟨_,tok⟩ :: ts =>
    match q,tok with
    | .initial,.nop => accepts .initial ts
    | .initial,.enter [] => accepts (.inside {} []) ts
    | .inside s ps,.nop => accepts (.inside s ps) ts
    | .inside s ps,.property key _ =>
      s.allowKey key && accepts (.inside (s.addKey key) ps) ts
    | .inside s ps,.enter name =>
      s.allowChild name && accepts (.inside {} (s.addChild name :: ps)) ts
    | .inside _ ps,.leave => accepts (resume ps) ts
    | _,_ => false

variable {s : Scope} {xs : List Token}

theorem Body.nonempty (body : Body s xs) : xs ≠ [] := by
  cases body <;> simp

theorem Body.accepts_append (body : Body s xs) (ps : List Scope) (suffix : List Token) :
    accepts (.inside s ps) (xs ++ suffix) = accepts (resume ps) suffix := by
  induction body generalizing ps suffix with
  | close => rfl
  | nop _ ih => exact ih ps suffix
  | property allowed _ ih =>
    rw [List.cons_append,accepts,allowed,Bool.true_and,ih]
  | child allowed _ _ inner tail =>
    rw [List.cons_append,List.append_assoc,accepts,allowed,Bool.true_and,inner,resume,tail]

theorem Root.accepted (root : Root xs) : accepts .initial xs = true := by
  induction root with
  | nop _ ih => exact ih
  | start body =>
    have ok := body.accepts_append [] []
    rw [List.append_nil] at ok
    exact ok

/-- Recover the exact child boundary, leaving the parent continuation
untouched. The second call consumes the remaining siblings. -/
theorem split_body {s : Scope} {xs : List Token} {ps : List Scope} (ok : accepts (.inside s ps) xs = true) :
    ∃ body rest, xs = body ++ rest ∧ Body s body ∧ accepts (resume ps) rest = true := by
  cases xs with
  | nil => cases ok
  | cons tok xs =>
    obtain ⟨pos,sym⟩ := tok
    cases sym with
    | leave => exact ⟨_,xs,rfl,.close,ok⟩
    | nop =>
      rw [accepts] at ok
      obtain ⟨front,rest,eq,body,tail⟩ := split_body ok
      exact ⟨⟨pos,.nop⟩ :: front,rest,by rw [eq];rfl,.nop body,tail⟩
    | property key field =>
      rw [accepts,Bool.and_eq_true] at ok
      obtain ⟨front,rest,eq,body,tail⟩ := split_body ok.2
      exact ⟨⟨pos,.property key field⟩ :: front,rest,by rw [eq];rfl,.property ok.1 body,tail⟩
    | enter name =>
      rw [accepts,Bool.and_eq_true] at ok
      obtain ⟨child,later,sub,inner,ret⟩ := split_body ok.2
      rw [resume] at ret
      obtain ⟨siblings,rest,eq,body,tail⟩ := split_body ret
      refine ⟨⟨pos,.enter name⟩ :: (child ++ siblings),rest,?_,.child ok.1 inner body,tail⟩
      rw [sub,eq,List.cons_append,List.append_assoc]
termination_by xs.length
decreasing_by
  all_goals subst_vars; simp only [List.length_cons,List.length_append];omega

theorem root_iff : accepts .initial xs = true ↔ Root xs := by
  refine ⟨fun ok => ?_,Root.accepted⟩
  induction xs with
  | nil => cases ok
  | cons tok xs ih =>
    obtain ⟨pos,sym⟩ := tok
    cases sym with
    | nop => exact .nop (ih ok)
    | leave | property => cases ok
    | enter name =>
      cases name with
      | cons => cases ok
      | nil =>
        rw [accepts] at ok
        obtain ⟨body,rest,eq,shape,tail⟩ := split_body ok
        cases rest with
        | nil => rw [List.append_nil] at eq;subst xs;exact .start shape
        | cons tok rest => cases tok;cases tail

end M0.Runtime.Fdt.Format
