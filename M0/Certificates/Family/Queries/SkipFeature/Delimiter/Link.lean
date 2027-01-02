import M0.Certificates.Family.Queries.SkipFeature.Delimiter.Proof

/-! Use exactly the library scanner's cursor recovery and bounds checks. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped ByteScan Property

set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

variable [w : Stack.Window] {h : Mask} {d : Data}
  {s : Model} {j used total left : Nat} {key : PAddr}

open private M0.Runtime.Reloc.Family.Queries.ByteScan.Cursor.state
  from M0.Certificates.Family.Queries.ByteScan.Link

/-- Both copies of the delimiter loop use exactly the same cursor
and output words. Redirect the checked result to the init site. -/
def redirect (t : Cut) : Cut :=
  { t with pc := if t.pc == (Loop.split 0).hit then hitPC else missPC }

def matched : ByteScan.Result → Bool
  | .hit .. => true
  | .miss .. => false

def length (width : Nat) : ByteScan.Result → Nat
  | .hit n _ => n
  | .miss _ => width

omit w in
private theorem outcome (key : PAddr) (src : Storage) (s : Model)
    (j used total left : Nat) (q : ByteScan.Result) :
    (((Loop.split key).finish src s j used total left q).1 == (Loop.split 0).hit) = matched q ∧
      q.blocks left / 2 = length left q := by
  cases q with
  | hit n byte =>
    constructor
    · change ((Loop.split 0).hit == (Loop.split 0).hit) = true
      exact beq_self_eq_true _
    · change (2*n+1)/2 = n
      omega
  | miss byte =>
    constructor
    · change ((Loop.split 0).miss == (Loop.split 0).hit) = false
      decide +kernel
    · change (2*left)/2 = left
      omega

theorem checked {n : Nat} {t : Cut} {src : Storage}
    (ok : ByteScan.apply h d (Loop.split 0).start s
      ⟨.split key,src,j,used,total⟩ = some (n,t)) :
    (∃ q, First key (src.text d) j (total-used) q ∧ n = q.blocks (total-used) ∧
      (t.pc == (Loop.split 0).hit) = matched q ∧ n / 2 = length (total-used) q) ∧
    Family.advance h d (Cut.freeze start s) n = some (redirect t) := by
  dsimp only [ByteScan.apply] at ok
  split at ok <;> try contradiction
  rename_i guard
  obtain ⟨bounds,state⟩ := Bool.and_eq_true_iff.mp guard
  obtain ⟨room,width,small,within⟩ := of_decide_eq_true bounds
  split at ok <;> try contradiction
  rename_i clear
  have first := First.seen key (src.text d) j (left:=total-used) (by omega)
  have path := run (d:=d) key src s (s.regs (Loop.split key).dst)
    (j:=j) (used:=used) (left:=total-used)
    first (by omega) width small within (Storage.permits clear)
  have eq := M0.Runtime.Reloc.Family.Queries.ByteScan.Cursor.state
    (s:=s) (c:=⟨.split key,src,j,used,total⟩) (pc:=(Loop.split 0).start)
    (Bool.and_eq_true_iff.mp state).1
  have input : Cut.freeze start s =
      Cut.freeze start ((Loop.split key).frame src s j used total (s.regs (Loop.split key).dst)) :=
    congrArg (fun c : Cut => {c with pc := start}) eq
  cases ok
  refine ⟨⟨_,first,rfl,outcome key src s j used total (total-used) _⟩,?_⟩
  rw [input,Family.advance,Cut.thaw]
  change (Family.run h d start _ _).map _ = _
  rw [path]
  cases search (src.text d) (Loop.split key).test j (total-used) <;> kernel_rfl

def rule (h : Mask) (d : Data) : Segments.Rule h d where
  apply pc s := do
    if pc = start then
      let some ⟨.split key,src,j,used,total⟩ := inferCursor (Loop.split 0).start s | none
      let (n,t) ← ByteScan.apply h d (Loop.split 0).start s ⟨.split key,src,j,used,total⟩
      return (n,redirect t)
    else none
  sound := by
    intro pc s n t ok
    dsimp only at ok
    split at ok <;> try contradiction
    subst pc
    split at ok <;> try contradiction
    obtain ⟨⟨m,out⟩,body,ret⟩ := Option.bind_eq_some_iff.mp ok
    cases ret
    exact (checked body).2

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
