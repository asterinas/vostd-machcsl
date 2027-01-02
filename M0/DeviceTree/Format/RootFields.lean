import M0.DeviceTree.Format.Success
import M0.Certificates.Family.Queries.FindNext.Opening.Link

/-! Derive the property records for the root's first child directly
from a checked document. Rejection of a gap in the middle of the
property list is a consequence of the lookup, not a syntax restriction. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open FindNext.RootFields (Fields)
open FindNext.RootFields.Padding (Pads)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

variable {dt : File} {doc : Document} {fill : Fill} {hdr : Header} {target : Name}
  {mask : Mask} {xs : List Token} {s : Scope} {j k n : Nat} {rs : Resources}

/-- The first recursive lookup may be a hit, or the first skipped
sibling. Its offset is independent of the remaining visits. -/
def Report.firstChild (r : Report) : Option Nat :=
  match r.calls with
  | v :: _ => some v.pos
  | [] => match r.outcome with
    | .found pos => some pos
    | _ => none

private def afterPad : Bool → List Token → Nat
  | true, ⟨_,.nop⟩ :: ts => afterPad true ts
  | _, tok :: _ => tok.pos
  | _, [] => 0

/-- Skip the leading NOPs at both places where the library accepts them.
With no root properties this is already the first child. -/
def fieldsAt : List Token → Nat
  | ⟨_,.nop⟩ :: ts => fieldsAt ts
  | ⟨_,.enter []⟩ :: ts => afterPad true ts
  | _ => 0

private theorem noChild (p n : Nat) (ts : List Token) :
    (seek hdr target n false (⟨p,.nop⟩::ts)).firstChild = none := by
  induction n generalizing p ts with
  | zero => rfl
  | succ n ih =>
    cases ts with
    | nil => cases n <;> rfl
    | cons tok ts =>
      obtain ⟨q,sym⟩ := tok
      cases sym with
      | enter | property => rfl
      | leave => cases n <;> rfl
      | nop => exact ih _ _

private theorem parts {tok : Token} (ok : (tok :: xs).all (visible dt mask) = true) :
    visible dt mask tok = true ∧ xs.all (visible dt mask) = true := by
  simpa only [List.all_cons,Bool.and_eq_true] using ok

private theorem seekFields (lim : Limits dt hdr) (body : Body s xs)
    (bytes : TokenStream dt hdr k xs) (free : xs.all (visible dt mask) = true)
    (leading : Bool) (hit : (seek hdr target n leading xs).firstChild = some j) :
    Fields dt mask hdr.stop (afterPad leading xs) j := by
  induction body generalizing k n leading with
  | close => cases n <;> cases hit
  | @nop _ pos ts _ ih =>
    cases leading with
    | false => rw [noChild] at hit; cases hit
    | true =>
      cases n with
      | zero => cases hit
      | succ n =>
        cases bytes with
        | step _ rest =>
          exact ih rest (parts free).2 true (n:=n) hit
  | @property _ pos key field ts allowed bodyTail ih =>
    cases n with
    | zero => cases hit
    | succ n =>
      cases bytes with
      | step raw rest =>
        obtain ⟨head,tail⟩ := parts free
        have keyOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).2
        have item := property lim raw keyOk head
        have later := ih rest tail false (n:=n) hit
        have off : afterPad false ts = position hdr ts := by
          cases ts with
          | nil => exact False.elim (bodyTail.nonempty rfl)
          | cons x => cases x with | mk p sym => cases sym <;> rfl
        rw [off,rest.position_eq] at later
        have start : afterPad leading (⟨pos,.property key field⟩::ts) = pos := by
          cases leading <;> rfl
        rw [start]
        exact ⟨.more rfl item later.items,later.room,later.childTag⟩
  | @child _ pos name inner tail _ nested _ _ _ =>
    cases n with
    | zero => cases hit
    | succ n =>
      rw [seek_child nested] at hit
      have eq : pos = j := by
        split at hit
        · exact Option.some.inj hit
        cases gap : firstGap inner with
        | some => rw [gap] at hit; cases hit
        | none => rw [gap] at hit; exact Option.some.inj hit
      subst j
      cases bytes with
      | step raw _ =>
        obtain ⟨_,room,tag⟩ := read_spec raw
        cases tag with
        | enter beginAt _ _ =>
          have word := token_word lim room beginAt (parts free).1
          cases leading <;> exact ⟨.done,room,word⟩

def bodyAt (h : Header) : List Token → Nat
  | ⟨_,.nop⟩ :: ts => bodyAt h ts
  | ⟨_,.enter []⟩ :: ts => position h ts
  | _ => 0

private theorem bodyPads (lim : Limits dt hdr) (body : Body s xs)
    (bytes : TokenStream dt hdr k xs) (free : xs.all (visible dt mask) = true) :
    Pads dt mask (position hdr xs) (afterPad true xs) := by
  induction body generalizing k with
  | close | property | child => exact .nil
  | @nop _ pos ts _ ih =>
    cases bytes with
    | step raw rest =>
      obtain ⟨_,room,tag⟩ := read_spec raw
      cases tag with
      | nop beginAt =>
        have tail := ih rest (parts free).2
        rw [rest.position_eq] at tail
        exact .more (token_word lim room beginAt (parts free).1) tail

private theorem directFields (lim : Limits dt hdr) (syntaxOk : Root xs)
    (bytes : TokenStream dt hdr k xs) (free : xs.all (visible dt mask) = true)
    (hit : (direct hdr target xs).firstChild = some j) :
    Pads dt mask (bodyAt hdr xs) (fieldsAt xs) ∧ Fields dt mask hdr.stop (fieldsAt xs) j := by
  induction syntaxOk generalizing k with
  | @start _ ts body =>
    cases bytes with
    | step _ rest =>
      exact ⟨bodyPads lim body rest (parts free).2,
        seekFields (n:=ts.length) lim body rest (parts free).2 true hit⟩
  | nop _ ih =>
    cases bytes with
    | step _ rest => exact ih rest (parts free).2 hit

theorem rootFields (valid : Valid dt doc fill) (read : Runtime.discover dt = some rs)
    (hit : (direct doc.hdr target doc.tokens).firstChild = some j) :
    Pads dt (scanMask dt) (bodyAt doc.hdr doc.tokens) (fieldsAt doc.tokens) ∧
      Fields dt (scanMask dt) (FindNext.Opening.limit dt) (fieldsAt doc.tokens) j := by
  have lim := Limits.of_header valid.head
  rw [show FindNext.Opening.limit dt = doc.hdr.stop from lim.structureEnd.symm]
  exact directFields lim valid.syntaxOk valid.bytes (valid.all_visible (valid.covered read true)) hit

end M0.Runtime.Fdt.Format.Library
