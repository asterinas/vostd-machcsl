import M0.DeviceTree.Format.Check

/-! Erasing padding tokens preserves the projection of a decoded stream.
Within a node the grammar is insensitive to padding placement, including
before a child that follows an earlier child. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

def keep (tok : Token) : Bool :=
  match tok.symbol with
  | .nop => false
  | _ => true

def strip (xs : List Token) := xs.filter keep

variable {xs : List Token} {s : Scope}

theorem Body.ends (body : Body s xs) : ∃ front pos, xs = front ++ [⟨pos,.leave⟩] := by
  induction body with
  | close => exact ⟨[],_,rfl⟩
  | @nop _ pos _ _ ih =>
    obtain ⟨front,k,rfl⟩ := ih
    exact ⟨⟨pos,.nop⟩ :: front,k,rfl⟩
  | @property _ pos key value _ _ _ ih =>
    obtain ⟨front,k,rfl⟩ := ih
    exact ⟨⟨pos,.property key value⟩ :: front,k,rfl⟩
  | @child _ pos name inside _ _ _ _ _ ih =>
    obtain ⟨front,k,rfl⟩ := ih
    exact ⟨⟨pos,.enter name⟩ :: (inside ++ front),k,by simp⟩

theorem Root.ends (root : Root xs) : ∃ front pos, xs = front ++ [⟨pos,.leave⟩] := by
  induction root with
  | @start pos _ body =>
    obtain ⟨front,k,rfl⟩ := body.ends
    exact ⟨⟨pos,.enter []⟩ :: front,k,rfl⟩
  | @nop pos _ _ ih =>
    obtain ⟨front,k,rfl⟩ := ih
    exact ⟨⟨pos,.nop⟩ :: front,k,rfl⟩

private theorem done_append (front : List Token) (pos : Nat) :
    accepts .done (front ++ [⟨pos,.leave⟩]) = false := by
  cases front with
  | nil => rfl
  | cons tok rest => cases tok; rfl

/-- A NOP can be placed before any complete structure token through
the closing root END_NODE. Bytes inside a token are not token slots. -/
theorem accepts_strip (q : State) (front : List Token) (pos : Nat) :
    accepts q (front ++ [⟨pos,.leave⟩]) = accepts q (strip front ++ [⟨pos,.leave⟩]) := by
  induction front generalizing q with
  | nil => rfl
  | cons tok ts ih =>
    obtain ⟨j,sym⟩ := tok
    cases q with
    | done => rw [done_append,done_append]
    | initial =>
      cases sym with
      | enter name =>
        cases name with
        | nil => exact ih _
        | cons => rfl
      | nop => exact ih _
      | _ => rfl
    | inside localScope outer =>
      cases sym <;> simp only [strip,List.filter_cons,keep,ite_true,ite_false,Bool.false_eq_true,
        List.cons_append,accepts] <;> first | exact ih _ | rw [ih];rfl

theorem root_strip_iff :
    Root xs ↔ ∃ front pos, xs = front ++ [⟨pos,.leave⟩] ∧ Root (strip front ++ [⟨pos,.leave⟩]) := by
  constructor
  · intro root
    obtain ⟨front,pos,eq⟩ := root.ends
    refine ⟨front,pos,eq,root_iff.mp ?_⟩
    rw [←accepts_strip,←eq]
    exact root.accepted
  rintro ⟨front,pos,rfl,clean⟩
  rw [←root_iff,accepts_strip]
  exact clean.accepted

/-- This statement keeps the payload references in file coordinates.
It does not identify absolute addresses across edits of the input. -/
theorem project_strip (xs : List Token) (stack : List Node) (t : PartialTree) :
    project (strip xs) stack t = project xs stack t := by
  induction xs generalizing stack t with
  | nil => rfl
  | cons tok ts ih =>
    obtain ⟨j,sym⟩ := tok
    unfold strip at ih ⊢
    cases sym <;> cases stack <;>
      simp only [List.filter_cons,keep,ite_true,ite_false,Bool.false_eq_true,project,ih]

end M0.Runtime.Fdt.Format
