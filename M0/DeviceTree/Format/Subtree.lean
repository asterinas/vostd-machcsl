import M0.DeviceTree.Format.Slice
import M0.DeviceTree.Format.Forest

/-! Select a subtree by its token position. The operation works on the
already decoded event list. It neither parses the original bytes again
nor requires a precomputed child boundary. -/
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

variable {doc : Document} {fill : Fill} {stop depth : Nat}

def classify (hdr : Header) (allowed : Token → Bool) (j : Nat) :
    List Token → Option (Nat × Nat)
  | ⟨p,.enter name⟩ :: rest =>
    if p = j then
      match Library.skip 0 rest with
      | .returned after =>
        let inner := rest.take (rest.length-after.length)
        if allowed ⟨p,.enter name⟩ && inner.all allowed then
          some (position hdr after - 4,peak inner)
        else none
      | _ => none
    else none
  | _ => none

def nodeAt (dt : File) (doc : Document) (mask : Mask) (j : Nat) : Option (Nat × Nat) :=
  classify doc.hdr (visible dt mask) j (doc.tokens.dropWhile (fun t => decide (t.pos < j)))

def shapeAt (doc : Document) (j : Nat) : Option (Nat × Nat) :=
  classify doc.hdr (fun _ => true) j (doc.tokens.dropWhile (fun t => decide (t.pos < j)))

private theorem classify_member {allow : Token → Bool} (ok : classify hdr allow j xs = some (stop,depth)) :
    ∃ name, (⟨j,.enter name⟩ : Token) ∈ xs := by
  cases xs with
  | nil => cases ok
  | cons tok ts =>
    obtain ⟨p,sym⟩ := tok
    cases sym with
    | enter name =>
      rw [classify] at ok
      split at ok
      · subst p;exact ⟨name,List.mem_cons_self ..⟩
      cases ok
    | _ => cases ok

theorem Valid.occurs (valid : Valid dt doc fill) (ok : nodeAt dt doc mask j = some (stop,depth)) :
    ∃ name, Occurs j name doc.tokens := by
  obtain ⟨name,mem⟩ := classify_member ok
  have sub := List.dropWhile_suffix (l := doc.tokens) (fun t => decide (t.pos < j))
  exact ⟨name,valid.syntaxOk.locate (sub.subset mem)⟩

/-- For a grammatical node, the token-order and relocation-mask checks
are jointly necessary and sufficient for this selector to accept it. -/
theorem nodeAt_iff {front inner after : List Token} (valid : Valid dt doc fill)
    (eq : doc.tokens = front ++ (⟨j,.enter key⟩ :: (inner ++ after)))
    (body : Body {} inner) :
    nodeAt dt doc mask j = some (stop,depth) ↔
      firstGap inner = none ∧ visible dt mask ⟨j,.enter key⟩ = true ∧
      inner.all (visible dt mask) = true ∧
      position doc.hdr after - 4 = stop ∧ peak inner = depth := by
  have bytes := valid.bytes
  rw [eq] at bytes
  rw [nodeAt,eq,bytes.drop.1,classify,ite_eq_left rfl,Library.skip_append body]
  cases h : firstGap inner with
  | some => simp
  | none =>
    simp only [Library.afterClose,List.length_append,Nat.add_sub_cancel,List.take_left]
    split
    · rename_i both
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
      simp [a,b]
    rename_i bad
    exact ⟨(by intro impossible;cases impossible),fun x =>
      False.elim (bad (Bool.and_eq_true_iff.mpr ⟨x.2.1,x.2.2.1⟩))⟩

/-- Construct the entire existing machine invariant from the structural
profile, a direct token-order check and readable spans. -/
theorem Valid.decoded (valid : Valid dt doc fill) (ok : nodeAt dt doc mask j = some (stop,depth)) :
    SkipEnter.Function.Tree.decode dt mask doc.hdr.stop j true = some (stop,depth) := by
  obtain ⟨key,chars,front,inner,after,eq,body⟩ := valid.occurs ok
  obtain ⟨order,clear,free,endAt,height⟩ := (nodeAt_iff valid eq body).mp ok
  have lex := valid.bytes
  rw [eq] at lex
  have bytes := lex.drop.2
  have lim := Limits.of_header valid.head
  cases bytes with
  | step first rest =>
    obtain ⟨al,room,dec⟩ := read_spec first
    cases dec with
    | enter tag raw _ =>
      have tagFree := of_decide_eq_true (Bool.and_eq_true_iff.mp clear).1
      have name := label (hdr := doc.hdr) raw chars clear
      change j % 4 = 0 at al
      dsimp only at rest
      rw [show align4 (j+5+key.length) = SkipReturn.body j key by
        unfold SkipReturn.body align4;omega] at rest
      obtain ⟨atPos,mid,props,children,_,_,_,_,later⟩ := body.segment lim rest free order
      rw [later.position_eq,Nat.add_sub_cancel] at endAt
      subst stop depth
      rw [SkipEnter.Function.Tree.decode,ite_eq_left tag,
        Reader.opening (j := j) name tagFree props room (Nat.le_succ _)]
      exact children _ (Nat.le_refl _)

theorem Valid.tree (valid : Valid dt doc fill) (ok : nodeAt dt doc mask j = some (stop,depth)) :
    ∃ key, SkipEnter.Function.Tree dt mask doc.hdr.stop j stop depth key true :=
  SkipEnter.Function.Tree.ofBytes (Limits.of_header valid.head).inside (valid.decoded ok)

end M0.Runtime.Fdt.Format
