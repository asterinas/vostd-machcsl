import M0.Certificates.Family.Queries.Piece
import M0.Certificates.Family.Queries.Cost

/-! Four compiled blocks consume the begin-node token of the next sibling.
The final sibling returns to the caller without consuming a token. -/
namespace M0.Runtime.Reloc.Pattern.Sweep
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Family

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def token (k : Kind) : List Probe :=
  [⟨.ptr k.stop,.lbu,.literal 0⟩, ⟨.ptr (k.stop.shift 1),.lbu,.literal 0⟩,
   ⟨.ptr (k.stop.shift 2),.lbu,.literal 0⟩, ⟨.ptr (k.stop.shift 3),.lb,.literal 1⟩]

section
variable [w : Stack.Window]

def linked (f : Frame) (k : Kind) : ISA.Snapshot :=
  let a := input f k
  let b := output f k
  { a with
    regs := a.regs |>.set 10 (.lit k.rest) |>.set 17 (.literal 65280)
      |>.set 18 (.ptr k.stop)
    cells := a.cells ++ ((b.cells.drop 1).take (b.cells.length - a.cells.length)) }

def linkPiece (f : Frame) (k : Kind) : Queries.Piece :=
  ⟨output f k,linked f k,
    (token k).foldl (fun bs q => bs.modify (ISA.index q.addr) (q :: ·)) (List.replicate 64 []),none⟩

def LinkProof (pick : Cut → SiteProof w) : Prop :=
  ∀ c k, (linkPiece (pick c).frame k).checked ((pick c).frame.writes k) 4 = true

end

theorem arguments_link : @LinkProof Stack.Window.whole argumentSites := by
  intro c k
  unfold argumentSites
  split <;> cases k <;> kernel_rfl

theorem deep_link : @LinkProof Stack.Window.deep deep := by
  intro c k
  unfold deep
  split
  · cases k <;> kernel_rfl
  split <;> cases k <;> kernel_rfl

variable [w : Stack.Window] {h : Mask} {d : Data} {f : Frame} {k : Kind}
  {p : Params} {ys : Cells}

/-- Only the caller cells outside this frame survive a subtree. -/
def linkFits (h : Mask) (d : Data) (f : Frame) (k : Kind) (p : Params) (ys : Cells) :=
  Family.Frame.covers (f.writes k) ((output f k).cut p).cells ((linked f k).cut p).cells ys &&
    (linkPiece f k).accepts p h {d with writable := f.writes k}

def linkResult (f : Frame) (k : Kind) (p : Params) (ys : Cells) :=
  append ((linked f k).cut p) (ys.filter (Family.Frame.outside (f.writes k)))

theorem extend_piece {s : Queries.Piece} {n : Nat} {u : Nat → Bool}
    (code : s.checked u n = true) (sub : Family.Frame.Allows d u)
    (cover : Family.Frame.covers u (s.initial.cut p).cells (s.final.cut p).cells ys = true)
    (obs : s.accepts p h {d with writable := u} = true) :
    Family.advance h d (append (s.initial.cut p) ys) n =
      some (append (s.final.cut p) (ys.filter (Family.Frame.outside u))) := by
  unfold Queries.Piece.checked at code
  split at code <;> try contradiction
  rename_i pf state hit
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  have rr := Path.run_ok (u := u) rfl obs valid hit
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  have large := Family.Frame.extend (ys := ys) (s := s.initial.state.eval p)
    (t := s.final.state.eval p) sub cover rr
  have thaw (pc : PAddr) (s : Model) :
      (append (Cut.freeze pc s) ys).model = {s with cells := s.cells ++ ys} :=
    Cut.thaw pc {s with cells := s.cells ++ ys}
  unfold Family.advance ISA.Snapshot.cut
  rw [thaw]
  change (Family.run h d s.initial.pc _ _).map _ = _
  rw [large]
  rfl

theorem link_ok (code : (linkPiece f k).checked (f.writes k) 4 = true)
    (sub : f.permitted k d = true) (ok : linkFits h d f k p ys = true) :
    Family.advance h d (append ((output f k).cut p) ys) 4 =
      some (linkResult f k p ys) := by
  obtain ⟨cover,obs⟩ := Bool.and_eq_true_iff.mp ok
  exact extend_piece code (Frame.allows sub) cover obs

/-- The plan selects the kind and form. The concrete cursor supplies only
the candidate bindings. The proof checks the input and all observations. -/
def sibling (pick : Cut → SiteProof w) (dt : File) (d : Data) (k : Kind)
    (form : Form) (more : Bool) (c : Cut) : Option Cut := do
  let (_,p,_) ← suggest dt c
  let f := (pick c).frame
  let ys := c.cells.drop (input f k).cells.length
  if fits (scanMask dt) d c f k p form ys then
    if more then
      let rest := ys.filter (Family.Frame.outside (f.writes k))
      if linkFits (scanMask dt) d f k p rest then some (linkResult f k p rest) else none
    else some (result f k p ys)
  else none

theorem sibling_ok {pick : Cut → SiteProof w} {dt : File} {form : Form} {more : Bool} {c t : Cut}
    (link : LinkProof pick) (ok : sibling pick dt d k form more c = some t) :
    Family.advance (scanMask dt) d c (blocks k form + if more then 4 else 0) = some t := by
  obtain ⟨⟨_,p,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i fit
  have first := fits_ok ((pick c).code k form) fit
  cases more
  · cases hit
    exact first
  · rw [ite_eq_left rfl] at hit
    rw [ite_eq_left rfl]
    split at hit <;> try contradiction
    rename_i good
    cases hit
    rw [Queries.advance_split,first,Option.bind_some]
    have sub := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp fit).1).1).2
    have last := link_ok (link c k) sub good
    exact last

end M0.Runtime.Reloc.Pattern.Sweep
