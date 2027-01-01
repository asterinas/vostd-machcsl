import M0.DeviceTree.Format.Shape
import M0.DeviceTree.Format.Contact

/-! Every completed skip in a direct component lookup covers an actual
subtree with the recorded close and depth. Consecutive calls touch
adjacent siblings. In particular a gap never silently advances the cursor. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

namespace Library

variable {target : Name} {v : Visit} {vs : List Visit} {leading : Bool}

def Starts (j : Nat) (vs : List Visit) : Prop :=
  ∀ v tail, vs = v::tail → v.pos = j

theorem Starts.none (j : Nat) : Starts j [] := by intro _ _ eq;cases eq

structure Completed (doc : Document) (target : Name) (v : Visit) : Prop where
  token : (⟨v.pos,.enter v.name⟩ : Token) ∈ doc.tokens
  named : 0 < v.name.length
  different : matchesName target v.name = false
  shape : shapeAt doc v.pos = some (v.stop,v.depth)

def Sequence (doc : Document) (target : Name) : List Visit → Prop
  | [] => True
  | v::vs => Completed doc target v ∧ Starts (v.stop+4) vs ∧ Sequence doc target vs

structure Observed (doc : Document) (target : Name) (r : Report) : Prop where
  sequence : Sequence doc target r.calls
  follows : Follows doc target r

private theorem Observed.empty {r : Report} (h : r.calls = []) : Observed doc target r :=
  ⟨by rw [h];trivial,Follows.empty h⟩

private theorem seek_nop (hdr : Header) (target : Name) (j n : Nat) (ts : List Token) :
    (seek hdr target n false (⟨j,.nop⟩::ts)).calls = [] := by
  induction n generalizing j ts with
  | zero => rfl
  | succ n ih =>
    rw [seek]
    cases ts with
    | nil => cases n <;> rfl
    | cons tok ts =>
      obtain ⟨pos,sym⟩ := tok
      cases sym with
      | enter | property => rfl
      | leave => cases n <;> rfl
      | nop => exact ih _ _

private theorem seek_starts (body : Body s xs) (after : s.children ≠ []) :
    Starts (position hdr xs) (seek hdr target n false xs).calls := by
  cases body with
  | close => cases n <;> exact Starts.none _
  | nop => rw [seek_nop];exact Starts.none _
  | property allowed _ =>
    exact False.elim (after (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp allowed).1).1))
  | child _ inner _ =>
    cases n with
    | zero => exact Starts.none _
    | succ n =>
      rw [seek_child inner]
      split
      · exact Starts.none _
      cases firstGap _ with
      | some => exact Starts.none _
      | none =>
        intro v vs eq
        cases eq
        rfl

private theorem next_pos (valid : Valid dt doc fill) (body : Body s xs)
    (part : ∃ front, doc.tokens = front ++ xs) : 4 ≤ position doc.hdr xs := by
  obtain ⟨front,eq⟩ := part
  have bytes := valid.bytes
  rw [eq] at bytes
  cases xs with
  | nil => cases body
  | cons tok xs =>
    have lo := bytes.lower (tok := tok) (by simp)
    have := (Limits.of_header valid.head).first
    rw [position]
    omega

private theorem seek_sequence (valid : Valid dt doc fill) (body : Body s xs)
    (part : ∃ front, doc.tokens = front ++ xs) :
    Observed doc target (seek doc.hdr target n leading xs) := by
  induction body generalizing n leading with
  | close => cases n <;> exact Observed.empty rfl
  | @nop _ p tail _ ih =>
    obtain ⟨front,eq⟩ := part
    have sub : ∃ before, doc.tokens = before ++ tail := ⟨front ++ [⟨p,.nop⟩],by simp [eq]⟩
    cases n with
    | zero => exact Observed.empty rfl
    | succ n =>
      cases leading with
      | true => exact ih (n := n) (leading := true) sub
      | false => exact Observed.empty (seek_nop _ _ _ _ _)
  | @property _ p key field tail _ _ ih =>
    obtain ⟨front,eq⟩ := part
    have sub : ∃ before, doc.tokens = before ++ tail :=
      ⟨front ++ [⟨p,.property key field⟩],by simp [eq]⟩
    cases n with
    | zero => exact Observed.empty rfl
    | succ n => exact ih (n := n) (leading := false) sub
  | @child _ pos name inner tail allowed body more _ ih =>
    obtain ⟨front,eq⟩ := part
    cases n with
    | zero => exact Observed.empty rfl
    | succ n =>
      rw [seek_child body]
      split
      · exact Observed.empty rfl
      rename_i ne
      cases gap : firstGap inner with
      | some => exact Observed.empty rfl
      | none =>
        have sub : ∃ before, doc.tokens = before ++ tail :=
          ⟨front ++ (⟨pos,.enter name⟩ :: inner),by simp [eq]⟩
        have nextOk := next_pos valid more sub
        have later := ih (n := n) (leading := false) sub
        refine ⟨⟨⟨?_,?_,Bool.eq_false_iff.mpr ne,(shapeAt_iff valid eq body).mpr ⟨gap,rfl,rfl⟩⟩,
          ?_,later.sequence⟩,later.follows.push ?_⟩
        · simp [eq]
        · have named := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
          cases name with
          | nil => contradiction
          | cons => exact Nat.succ_pos _
        · rw [Nat.sub_add_cancel nextOk]
          exact seek_starts more (by simp [Scope.addChild])
        intro none
        exact ⟨tail,sub,(Nat.sub_add_cancel nextOk).symm,contact more (by simp [Scope.addChild]) none⟩

theorem observed (valid : Valid dt doc fill) (target : Name) :
    Observed doc target (direct doc.hdr target doc.tokens) := by
  have go (xs : List Token) (root : Root xs) (part : ∃ front, doc.tokens = front ++ xs) :
      Observed doc target (direct doc.hdr target xs) := by
    induction root with
    | @nop pos _ _ ih =>
      obtain ⟨front,eq⟩ := part
      exact ih ⟨front ++ [⟨pos,.nop⟩],by simp [eq]⟩
    | @start pos _ body =>
      obtain ⟨front,eq⟩ := part
      exact seek_sequence valid body ⟨front ++ [⟨pos,.enter []⟩],by simp [eq]⟩
  exact go _ valid.syntaxOk ⟨[],rfl⟩

theorem sequence (valid : Valid dt doc fill) (target : Name) :
    Sequence doc target (direct doc.hdr target doc.tokens).calls :=
  (observed valid target).sequence

end Library

end M0.Runtime.Fdt.Format
