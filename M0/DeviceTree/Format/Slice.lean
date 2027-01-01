import M0.DeviceTree.Format.Peak

/-! Locate an arbitrary node, together with its complete body and the
continuation after the closing END_NODE. All locations are file offsets. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

variable {name : Name} {xs ts ys : List Token} {s : Scope}

def Occurs (j : Nat) (name : Name) (xs : List Token) : Prop :=
  (∀ c ∈ name, c < 128) ∧ ∃ before inner after,
    xs = before ++ (⟨j,.enter name⟩ :: (inner ++ after)) ∧ Body {} inner

theorem Occurs.around (hit : Occurs j name xs) (front back : List Token) :
    Occurs j name (front ++ (xs ++ back)) := by
  obtain ⟨ascii,before,inner,after,rfl,body⟩ := hit
  exact ⟨ascii,front ++ before,inner,after ++ back,by simp,body⟩

theorem Body.locate (body : Body s xs) (mem : (⟨j,.enter name⟩ : Token) ∈ xs) :
    Occurs j name xs := by
  induction body with
  | close => simp at mem
  | @nop _ p _ _ ih =>
    obtain ⟨chars,before,inner,after,rfl,valid⟩ := ih (by simpa using mem)
    exact ⟨chars,⟨p,.nop⟩ :: before,inner,after,rfl,valid⟩
  | @property _ p key field _ _ _ ih =>
    obtain ⟨chars,before,inner,after,rfl,valid⟩ := ih (by simpa using mem)
    exact ⟨chars,⟨p,.property key field⟩ :: before,inner,after,rfl,valid⟩
  | @child _ p child inner after allowed node _ sub tail =>
    rcases List.mem_cons.mp mem with eq|later
    · cases eq
      exact ⟨node_ascii (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1,
        [],inner,after,rfl,node⟩
    rcases List.mem_append.mp later with a|b
    · exact (sub a).around [⟨p,.enter child⟩] after
    have hit := (tail b).around (⟨p,.enter child⟩ :: inner) []
    simpa using hit

theorem Root.locate (root : Root xs) (mem : (⟨j,.enter name⟩ : Token) ∈ xs) :
    Occurs j name xs := by
  induction root with
  | @nop p _ _ ih =>
    obtain ⟨chars,before,inner,after,rfl,valid⟩ := ih (by simpa using mem)
    exact ⟨chars,⟨p,.nop⟩ :: before,inner,after,rfl,valid⟩
  | @start p body valid =>
    rcases List.mem_cons.mp mem with eq|later
    · cases eq
      exact ⟨by simp,[],body,[],by simp,valid⟩
    have hit := (valid.locate later).around [⟨p,.enter []⟩] []
    simpa using hit

/-- The implicit END token has position stop-4. -/
def position (h : Header) : List Token → Nat
  | [] => h.stop-4
  | tok :: _ => tok.pos

theorem TokenStream.position_eq (bytes : TokenStream dt hdr j xs) :
    position hdr xs = j := by
  cases bytes with
  | last done =>
    obtain ⟨_,_,dec⟩ := read_spec done
    cases dec with
    | last _ bound => rw [position];omega
  | step => rfl

theorem TokenStream.lower (bytes : TokenStream dt hdr j xs) {tok : Token} (mem : tok ∈ xs) :
    j ≤ tok.pos := by
  induction bytes with
  | last => contradiction
  | step first _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact Nat.le_refl _
    have bound := read_bound first
    have h := ih later
    omega

/-- Offsets are strictly increasing, so selecting a token by address
finds exactly this occurrence, including when names repeat at other levels. -/
theorem TokenStream.drop {tok : Token} (bytes : TokenStream dt hdr j (xs ++ tok :: ts)) :
    (xs ++ tok :: ts).dropWhile (fun t => decide (t.pos < tok.pos)) = tok :: ts ∧
      TokenStream dt hdr tok.pos (tok :: ts) := by
  induction xs generalizing j with
  | nil =>
    simp only [List.nil_append] at bytes ⊢
    cases bytes with
    | step first more => exact ⟨by simp, .step first more⟩
  | cons x xs ih =>
    rw [List.cons_append] at bytes ⊢
    cases bytes with
    | step first rest =>
      have lo := (read_bound first).1
      have hi := rest.lower (tok := tok) (by simp)
      obtain ⟨drop,tail⟩ := ih rest
      refine ⟨?_,tail⟩
      rw [List.dropWhile,decide_eq_true (by dsimp;omega)]
      exact drop

end M0.Runtime.Fdt.Format
