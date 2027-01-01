import M0.DeviceTree.Format.Padding

/-! Control-flow model for the property and child loops in fdt 0.1.5,
src/node.rs lines 455–473. It takes a checked node body, immediately
after the name. Its outputs describe token order, with no assumptions
about a particular machine stack or the parser's other APIs. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

namespace Library

inductive Follower where
  | property
  | child
  deriving Repr, DecidableEq

/-- The final NOP of a run and the nonclosing token directly after it. -/
structure Gap where
  pad : Nat
  after : Nat
  kind : Follower
  deriving Repr, DecidableEq

def gap (pad : Nat) : List Token → Option Gap
  | ⟨pos,.enter _⟩ :: _ => some ⟨pad,pos,.child⟩
  | ⟨pos,.property _ _⟩ :: _ => some ⟨pad,pos,.property⟩
  | _ => none

def firstGap : List Token → Option Gap
  | [] => none
  | ⟨p,.nop⟩ :: ts =>
    match gap p ts with
    | some g => some g
    | none => firstGap ts
  | ⟨_,.enter _⟩ :: ts | ⟨_,.property _ _⟩ :: ts | ⟨_,.leave⟩ :: ts => firstGap ts

inductive Skip where
  | returned (rest : List Token)
  | unexpected (g : Gap)
  | incomplete

/-- On a checked body, properties precede children. The only remaining
order issue is the terminal skip_nops followed by the END_NODE test.
Depth counts pending recursive returns. -/
def skip (depth : Nat) : List Token → Skip
  | [] => .incomplete
  | ⟨_,.enter _⟩ :: ts => skip (depth+1) ts
  | ⟨_,.property _ _⟩ :: ts => skip depth ts
  | ⟨p,.nop⟩ :: ts =>
    match gap p ts with
    | some g => .unexpected g
    | none => skip depth ts
  | ⟨_,.leave⟩ :: ts =>
    match depth with
    | 0 => .returned ts
    | d+1 => skip d ts

def afterClose (suffix : List Token) : Nat → Skip
  | 0 => .returned suffix
  | d+1 => skip d suffix

variable {s : Scope} {xs : List Token}

private theorem gap_append (p : Nat) (ne : xs ≠ []) (tail : List Token) :
    gap p (xs ++ tail) = gap p xs := by
  cases xs with
  | nil => contradiction
  | cons tok ts => obtain ⟨_,sym⟩ := tok;cases sym <;> rfl

private theorem append_leave (front back : List Token) (pos : Nat) :
    firstGap ((front ++ [⟨pos,.leave⟩]) ++ back) =
      match firstGap (front ++ [⟨pos,.leave⟩]) with
      | some g => some g
      | none => firstGap back := by
  induction front with
  | nil => rfl
  | cons tok ts ih =>
    obtain ⟨p,sym⟩ := tok
    cases sym with
    | nop =>
      rw [List.cons_append,List.cons_append,firstGap,firstGap,
        gap_append p (by simp) back]
      cases gap p (ts ++ [⟨pos,.leave⟩]) with
      | none => exact ih
      | some => rfl
    | _ => exact ih

theorem firstGap_append (body : Body s xs) (suffix : List Token) :
    firstGap (xs ++ suffix) =
      match firstGap xs with
      | some g => some g
      | none => firstGap suffix := by
  obtain ⟨front,pos,eq⟩ := body.ends
  rw [eq,append_leave]

/-- Exact outcome of the token-order model on every grammatical body,
even when the first offending boundary is in a descendant. -/
theorem skip_append (body : Body s xs) (depth : Nat) (suffix : List Token) :
    skip depth (xs ++ suffix) =
      match firstGap xs with
      | some g => .unexpected g
      | none => afterClose suffix depth := by
  induction body generalizing depth suffix with
  | close => cases depth <;> rfl
  | @nop _ p ts body ih =>
    rw [List.cons_append,skip,firstGap,gap_append p body.nonempty suffix]
    cases gap p ts <;> simp [ih]
  | property _ _ ih => exact ih depth suffix
  | @child _ _ _ inner tail _ body _ childIH tailIH =>
    rw [List.cons_append,List.append_assoc,skip,childIH,firstGap,firstGap_append body]
    cases firstGap inner with
    | some => rfl
    | none => exact tailIH depth suffix

theorem skip_iff (body : Body s xs) (suffix : List Token) :
    skip 0 (xs ++ suffix) = .returned suffix ↔ firstGap xs = none := by
  rw [skip_append body]
  cases firstGap xs <;> simp [afterClose]

end Library

end M0.Runtime.Fdt.Format
