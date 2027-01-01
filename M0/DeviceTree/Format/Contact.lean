import M0.DeviceTree.Format.Find

/-! What remains at the parent cursor after the last completed skip.
A matching child begins at the cursor. A stopping gap starts with one
or more NOPs and ends at another child's opening. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

namespace Library

variable {s : Scope} {xs ts : List Token} {target : Name} {v : Visit} {g : Gap}
  {doc : Document} {fill : Fill} {leading : Bool} {r : Report} {o : Outcome}

inductive Before : Gap → List Token → Prop where
  | last {p q : Nat} {name : Name} {rest : List Token} :
      Before ⟨p,q,.child⟩ (⟨p,.nop⟩ :: ⟨q,.enter name⟩ :: rest)
  | more {g : Gap} {p : Nat} {rest : List Token} (later : Before g rest) :
      Before g (⟨p,.nop⟩ :: rest)

inductive Closing : List Token → Prop where
  | close {q : Nat} : Closing [⟨q,.leave⟩]
  | pad {p : Nat} {rest : List Token} (later : Closing rest) : Closing (⟨p,.nop⟩ :: rest)

def Contact (target : Name) (outcome : Outcome) (xs : List Token) : Prop :=
  match outcome with
  | .stopped gap => Before gap xs
  | .missing => Closing xs
  | .found pos => ∃ name tail, xs = ⟨pos,.enter name⟩ :: tail ∧ matchesName target name = true
  | _ => True

def After (doc : Document) (target : Name) (v : Visit) (outcome : Outcome) : Prop :=
  ∃ xs, (∃ front, doc.tokens = front ++ xs) ∧ position doc.hdr xs = v.stop+4 ∧
    Contact target outcome xs

def Follows (doc : Document) (target : Name) (r : Report) : Prop :=
  ∀ v, r.calls.getLast? = some v → After doc target v r.outcome

theorem Follows.empty (h : r.calls = []) : Follows doc target r := by
  intro v eq
  rw [h] at eq
  cases eq

theorem Follows.push (h : Follows doc target r)
    (last : r.calls = [] → After doc target v r.outcome) :
    Follows doc target (r.push v) := by
  intro w eq
  change (v :: r.calls).getLast? = some w at eq
  cases calls : r.calls with
  | nil =>
    rw [calls] at eq
    cases eq
    exact last calls
  | cons u vs =>
    apply h
    rw [calls] at eq ⊢
    exact eq

private def Padded (outcome : Outcome) (xs : List Token) : Prop :=
  match outcome with
  | .stopped gap => Before gap xs
  | .missing => Closing xs
  | .found _ => False
  | _ => True

private theorem contact_nop (body : Body s ts) (after : s.children ≠ []) (p : Nat) :
    Padded (seek hdr target n false (⟨p,.nop⟩ :: ts)).outcome
      (⟨p,.nop⟩ :: ts) := by
  induction n generalizing p ts with
  | zero => trivial
  | succ n ih =>
    cases body with
    | close =>
      cases n with
      | zero => trivial
      | succ => exact Closing.pad .close
    | @nop _ q later tail =>
      have sub := ih tail q
      change Padded (seek hdr target n false (⟨q,.nop⟩::later)).outcome _
      cases eq : (seek hdr target n false (⟨q,.nop⟩::later)).outcome <;> rw [eq] at sub
      · exact sub
      · exact Closing.pad sub
      · exact Before.more sub
      · trivial
      · trivial
    | property allowed _ =>
      exact False.elim (after (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp allowed).1).1))
    | child => exact Before.last

theorem contact (body : Body s xs) (after : s.children ≠ [])
    (empty : (seek hdr target n false xs).calls = []) :
    Contact target (seek hdr target n false xs).outcome xs := by
  cases body with
  | close =>
    cases n with
    | zero => trivial
    | succ => exact Closing.close
  | @nop _ p ts tail =>
    have sub := contact_nop (n:=n) (hdr:=hdr) (target:=target) tail after p
    cases eq : (seek hdr target n false (⟨p,.nop⟩::ts)).outcome <;> rw [eq] at sub
    · exact False.elim sub
    all_goals exact sub
  | property allowed _ =>
    exact False.elim (after (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp allowed).1).1))
  | @child _ pos name inner tail _ body _ =>
    cases n with
    | zero => trivial
    | succ n =>
      rw [seek_child body] at empty ⊢
      split
      · exact ⟨name,_,rfl,by assumption⟩
      rename_i diff
      rw [ite_eq_right diff] at empty
      cases h : firstGap inner with
      | some => trivial
      | none => rw [h] at empty; cases empty

end Library

end M0.Runtime.Fdt.Format
