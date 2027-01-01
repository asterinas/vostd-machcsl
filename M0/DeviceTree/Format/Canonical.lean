import M0.DeviceTree.Format.Find

/-! Compare direct component lookup with the control flow obtained by
ignoring all NOPs. File offsets stay fixed. This comparison is about
where the search stops, even when two different branches both return
an empty option in the Rust source. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

variable {s : Scope} {xs ts : List Token}

theorem Body.stripped (body : Body s xs) : Body s (strip xs) := by
  induction body with
  | close => exact .close
  | nop _ ih => exact ih
  | property ok _ ih => exact .property ok ih
  | child ok _ _ inside rest =>
    simp only [strip,List.filter_cons,keep,ite_true,List.filter_append]
    exact .child ok inside rest

namespace Library

theorem no_gap_strip (xs : List Token) : firstGap (strip xs) = none := by
  induction xs with
  | nil => rfl
  | cons tok xs ih =>
    obtain ⟨p,symbol⟩ := tok
    cases symbol <;> exact ih

def Outcome.regular : Outcome → Prop
  | .found _ | .missing => True
  | _ => False

structure Comparison (actual canonical : Outcome) : Prop where
  halted : actual ≠ .incomplete
  complete : canonical.regular
  equal : actual.regular → actual = canonical

variable {target : Name} {m : Nat} {leading clean : Bool}

private theorem compare_seek (body : Body s xs)
    (room : xs.length ≤ n) (enough : (strip xs).length ≤ m) :
    Comparison (seek hdr target n leading xs).outcome
      (seek hdr target m clean (strip xs)).outcome := by
  induction body generalizing leading clean n m with
  | close =>
    cases n with
    | zero => simp at room
    | succ =>
      cases m with
      | zero => simp [strip,keep] at enough
      | succ => exact ⟨by simp [seek],trivial,fun _ => rfl⟩
  | @nop _ pos tail body ih =>
    cases n with
    | zero => simp at room
    | succ n =>
      have lower : tail.length ≤ n := by rw [List.length_cons] at room;omega
      cases leading with
      | true => exact ih (leading:=true) lower enough
      | false =>
        have nextResult := ih (n:=n) (m:=m) (leading:=false)
          (clean:=clean) lower enough
        rw [seek]
        cases gap pos tail with
        | none => exact nextResult
        | some => exact ⟨by simp,nextResult.complete,fun h => False.elim h⟩
  | @property _ pos key field tail allowed body ih =>
    rw [List.length_cons] at room
    change (strip tail).length + 1 ≤ m at enough
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        exact ih (n:=n) (m:=m) (leading:=false) (clean:=false) (by omega) (by omega)
  | @child _ pos name inside tail allowed body more _ ih =>
    rw [List.length_cons,List.length_append] at room
    have head : strip (⟨pos,.enter name⟩ :: (inside ++ tail)) =
        ⟨pos,.enter name⟩ :: (strip inside ++ strip tail) := by
      simp [strip,List.filter_cons,keep]
    rw [head,List.length_cons,List.length_append] at enough
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [head,seek_child body,seek_child body.stripped,no_gap_strip]
        split
        · exact ⟨by simp,trivial,fun _ => rfl⟩
        have tailResult := ih (n:=n) (m:=m) (leading:=false) (clean:=false)
          (by omega) (by omega)
        cases firstGap inside with
        | none => exact tailResult
        | some => exact ⟨by simp,tailResult.complete,fun h => False.elim h⟩

theorem compare_direct (root : Root xs) (hdr : Header) (target : Name) :
    Comparison (direct hdr target xs).outcome (direct hdr target (strip xs)).outcome := by
  induction root with
  | nop _ ih => exact ih
  | start body =>
    exact compare_seek (leading:=true) (clean:=true) body (Nat.le_refl _) (Nat.le_refl _)

theorem seek_total (body : Body s xs) (target : Name) (leading : Bool) (enough : xs.length ≤ n) :
    (seek hdr target n leading xs).outcome ≠ .incomplete :=
  (compare_seek (hdr:=hdr) (target:=target) (leading:=leading) (clean:=true)
    body enough (Nat.le_refl _)).halted

theorem direct_total (root : Root xs) (target : Name) :
    (direct hdr target xs).outcome ≠ .incomplete :=
  (compare_direct root hdr target).halted

theorem query_total {fill : Fill} (ok : check dt fill = true) (target : String) :
    ∃ result, query dt target fill = some result ∧ result ≠ .incomplete := by
  obtain ⟨doc,valid⟩ := check_iff.mp ok
  exact ⟨_,by rw [query,decode_iff.mpr valid];rfl,direct_total valid.syntaxOk (ascii target)⟩

def canonical (doc : Document) (target : String) :=
  (direct doc.hdr (ascii target) (strip doc.tokens)).outcome

/-- The normal search outcome is unchanged by ignoring NOPs. Conversely,
the stripped stream can never yield either diagnostic or run out of fuel. -/
theorem compatible {doc : Document} {fill : Fill} (valid : Valid dt doc fill) (target : String) :
    query dt target fill = some (canonical doc target) ↔
      (direct doc.hdr (ascii target) doc.tokens).outcome.regular := by
  have cmp := compare_direct valid.syntaxOk doc.hdr (ascii target)
  rw [query,decode_iff.mpr valid,Option.map_some,Option.some.injEq]
  exact ⟨fun eq => eq.symm ▸ cmp.complete,cmp.equal⟩

end Library

end M0.Runtime.Fdt.Format
