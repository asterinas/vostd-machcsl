import M0.DeviceTree.Format.Children

/-! fdt 0.1.5 Fdt::find_node retries a failed direct search through
/aliases. For an absolute single-component path the retry can return
no value. The requested alias would start with a slash, which is
forbidden in a property name. The retry also cannot encounter a new
skip assertion after a direct miss. -/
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

variable {wanted : Name}

private def proper : Token → Bool
  | ⟨_,.property key _⟩ => propertyName key
  | _ => true

private theorem proper_body (body : Body s xs) : xs.all proper = true := by
  induction body with
  | close => rfl
  | nop _ ih => exact ih
  | property ok _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2,ih⟩
  | child _ _ _ a b => simp [proper,List.all_append,a,b]

private theorem proper_root (root : Root xs) : xs.all proper = true := by
  induction root with
  | nop _ ih => exact ih
  | start body => simp [proper,proper_body body]

private theorem slash_absent (ok : xs.all proper = true) (wanted : Name) :
    (properties xs).lookup (47 :: wanted) = none := by
  induction xs with
  | nil => rfl
  | cons tok xs ih =>
    obtain ⟨j,sym⟩ := tok
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases sym with
    | enter | leave => rfl
    | nop => exact ih ok.2
    | property key field =>
      have good : propertyName key = true := ok.1
      have different : key ≠ 47 :: wanted := by
        intro eq
        subst key
        simp [propertyName,propertyChar,componentChar,letter] at good
      have neq : (47::wanted == key) = false :=
        Bool.eq_false_iff.mpr fun eq => different (beq_iff_eq.mp eq).symm
      simp [properties,List.lookup,neq,ih ok.2]

/-- Property search at the alias node, before interpreting any value.
The name supplied to resolve_node retains the leading slash. -/
def aliasProperty (doc : Document) (j : Nat) (key : Name) : Option Field :=
  let fromNode := doc.tokens.dropWhile (fun t => decide (t.pos < j))
  (properties fromNode.tail).lookup (47 :: key)

theorem alias_absent (valid : Valid dt doc fill) (j : Nat) (key : Name) :
    aliasProperty doc j key = none := by
  have all := proper_root valid.syntaxOk
  have sub := List.dropWhile_suffix (l := doc.tokens) (fun t => decide (t.pos < j))
  exact slash_absent (List.all_eq_true.mpr fun t mem =>
    List.all_eq_true.mp all t (sub.subset (List.mem_of_mem_tail mem))) key

def Outcome.empty : Outcome → Prop
  | .missing | .stopped _ => True
  | _ => False

def Outcome.safe : Outcome → Prop
  | .found _ | .missing | .stopped _ => True
  | _ => False

/-- Before the first direct miss, the alias search either finds an
earlier sibling or completes exactly the same skips. -/
private theorem retry (body : Body s xs)
    (miss : (seek hdr target n leading xs).outcome.empty) :
    (seek hdr wanted n leading xs).outcome.safe := by
  induction body generalizing n leading with
  | close =>
    cases n with
    | zero => cases miss
    | succ => trivial
  | @nop _ p tail _ ih =>
    cases n with
    | zero => cases miss
    | succ n =>
      cases leading with
      | true => exact ih (n:=n) (leading:=true) miss
      | false =>
        rw [seek] at miss ⊢
        cases eq : gap p tail with
        | some => trivial
        | none => rw [eq] at miss; exact ih (n:=n) (leading:=false) miss
  | property _ _ ih =>
    cases n with
    | zero => cases miss
    | succ n => exact ih (n:=n) (leading:=false) miss
  | @child _ p name inner tail _ body more _ ih =>
    cases n with
    | zero => cases miss
    | succ n =>
      rw [seek_child body] at miss ⊢
      split at miss
      · cases miss
      split
      · trivial
      cases eq : firstGap inner <;> rw [eq] at miss
      · exact ih (n:=n) (leading:=false) miss
      cases miss

theorem retry_safe (root : Root xs) (wanted : Name)
    (miss : (direct hdr target xs).outcome.empty) :
    (direct hdr wanted xs).outcome.safe := by
  induction root with
  | nop _ ih => exact ih miss
  | @start _ tail body =>
    exact retry (n:=tail.length) (leading:=true) (hdr:=hdr) (target:=target)
      (wanted:=wanted) body miss

inductive Lookup where
  | found (pos : Nat)
  | absent
  | unexpected (g : Gap)
  | incomplete
  | aliasValue (payload : Field)

def Outcome.result : Outcome → Lookup
  | .found pos => .found pos
  | .missing | .stopped _ => .absent
  | .unexpected g => .unexpected g
  | .incomplete => .incomplete

def fallback (doc : Document) (key : Name) : Lookup :=
  match (direct doc.hdr (ascii "aliases") doc.tokens).outcome with
  | .found j =>
    match aliasProperty doc j key with
    | none => .absent
    | some p => .aliasValue p
  | other => other.result

def absolute (doc : Document) (key : Name) : Lookup :=
  match (direct doc.hdr key doc.tokens).outcome with
  | .missing | .stopped _ => fallback doc key
  | other => other.result

private theorem fallback_empty (valid : Valid dt doc fill)
    (miss : (direct doc.hdr target doc.tokens).outcome.empty) :
    fallback doc target = .absent := by
  have safe := retry_safe valid.syntaxOk (ascii "aliases") miss
  unfold fallback
  cases eq : (direct doc.hdr (ascii "aliases") doc.tokens).outcome <;> rw [eq] at safe
  · simp [alias_absent valid]
  · rfl
  · rfl
  · cases safe
  cases safe

/-- For the component model, public lookup and direct lookup have
identical results after mapping ordinary exhaustion and early exit to
absence. The assertion remains a separate outcome. -/
theorem absolute_eq (valid : Valid dt doc fill) (target : Name) :
    absolute doc target = (direct doc.hdr target doc.tokens).outcome.result := by
  unfold absolute
  cases eq : (direct doc.hdr target doc.tokens).outcome <;> try rfl
  all_goals exact fallback_empty valid (by rw [eq];trivial)

end Library

end M0.Runtime.Fdt.Format
