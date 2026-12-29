import M0.Layout.FdtKeys
import M0.Certificates.Checks.Sweep.Code
import M0.Certificates.Checks.Sweep.Focus
import M0.Certificates.Family.Frame
import M0.Certificates.Checks.ISA.Apply

/-! Reuse the subtree loop with an arbitrary caller stack. The input
prefix contains only the six fresh spills. The caller retains all its
disjoint facts, in order, even across a second pass over the tree. -/
namespace M0.Runtime.Reloc.Pattern.Sweep
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536


open Family

def Frame.permitted (f : Frame) (k : Kind) (d : Data) : Bool :=
  let test := fun i => !f.writes k i || d.writable i
  (List.range k.depth).all (fun j => test (f.stack k-k.depth+j)) &&
  (List.range 16).all (fun j => test (f.cursor+j))

theorem Frame.allows {k : Kind} {f : Frame} {d : Data} (ok : f.permitted k d = true) :
    Family.Frame.Allows d (f.writes k) := by
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp ok
  intro i hit
  have bounds := of_decide_eq_true hit
  have deepEnough : 72 ≤ k.depth := by cases k <;> decide
  by_cases before : f.stack k - k.depth ≤ i ∧ i < f.stack k
  · have test := List.all_eq_true.mp low (i-(f.stack k-k.depth)) (List.mem_range.mpr (by omega))
    dsimp only at test
    rw [Nat.add_sub_of_le before.1,hit] at test
    exact test
  have test := List.all_eq_true.mp high (i-f.cursor) (List.mem_range.mpr (by omega))
  dsimp only at test
  rw [Nat.add_sub_of_le (show f.cursor ≤ i by omega),hit] at test
  exact test

variable [w : Stack.Window] {d : Data} {h : Mask} {f : Frame} {k : Kind} {p : Params} {form : Form}
  {c t : Cut} {ys : Cells} {n : Nat} {dt : File}

/-- A frame is tied to the stack window used to verify its instructions. -/
structure SiteProof (w : Stack.Window) where
  frame : Frame
  code : ∀ k form, @checked w frame k form = true

def argumentSites (c : Cut) : SiteProof Stack.Window.whole :=
  if c.regs[8]? = some (.lit (@Stack.addr Stack.Window.whole args.cursor))
  then ⟨args,args_checked⟩ else ⟨argsAgain,argsAgain_checked⟩

def deep (c : Cut) : SiteProof Stack.Window.deep :=
  if c.regs[8]? = some (.lit (@Stack.addr Stack.Window.deep initrd.cursor)) then
    ⟨initrd,initrd_checked⟩
  else if c.regs[8]? = some (.lit (@Stack.addr Stack.Window.deep reserved.cursor)) then
    ⟨reserved,reserved_checked⟩
  else ⟨reservedAgain,reservedAgain_checked⟩

def append (c : Cut) (ys : Cells) : Cut := {c with cells := c.cells ++ ys}

def fits (h : Mask) (d : Data) (c : Cut) (f : Frame) (k : Kind) (p : Params) (form : Form)
    (ys : Cells) : Bool :=
  ISA.same c (append ((input f k).cut p) ys) && f.permitted k d &&
  Family.Frame.covers (f.writes k) ((input f k).cut p).cells ((output f k).cut p).cells ys &&
  (observes (f.reads k form) p h {d with writable := f.writes k} &&
    (f.path k).valid p h {d with writable := f.writes k})

def result (f : Frame) (k : Kind) (p : Params) (ys : Cells) :=
  append ((output f k).cut p) (ys.filter (Family.Frame.outside (f.writes k)))

theorem fits_ok (code : checked f k form = true) (ok : fits h d c f k p form ys = true) :
    Family.advance h d c (blocks k form) = some (result f k p ys) := by
  obtain ⟨env,obs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨env,cover⟩ := Bool.and_eq_true_iff.mp env
  obtain ⟨start,sub⟩ := Bool.and_eq_true_iff.mp env
  unfold checked at code
  split at code <;> try contradiction
  rename_i pf state hit
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  rw [observes_eq] at obs
  have rr := Path.run_ok (u := f.writes k) rfl obs valid hit
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  have large := Family.Frame.extend (ys := ys) (s := (input f k).state.eval p)
    (t := (output f k).state.eval p) (Frame.allows sub) cover rr
  rw [ISA.same_eq start]
  have thaw (pc : PAddr) (s : Model) :
      (append (Cut.freeze pc s) ys).model = {s with cells := s.cells ++ ys} :=
    Cut.thaw pc {s with cells := s.cells ++ ys}
  unfold Family.advance ISA.Snapshot.cut
  rw [thaw]
  change (Family.run h d startPC _ _).map _ = _
  rw [large]
  rfl

def suggest (dt : File) (c : Cut) : Option (Kind × Params × Form) := do
  let some (Value.ptr a) := c.regs[18]? | none
  let some (Value.lit prev) := c.regs[17]? | none
  let base := a.toNat
  let k := if dt.byte (base+5) = 111 then Kind.core else Kind.cpu
  let pos := base - Fdt.word dt 8
  let p ← parameters dt (base-k.offset.toNat) (Fdt.word dt 12 - 4) (Fdt.word dt 36 - pos - k.room)
    (dt.byte (base+8) - 1) (dt.byte (base+9) - 1) (dt.byte (base+10) - 1)
    (prev - FdtKeys.utf8).toNat 0
  return (k,if k = .cpu then p.cpu dt base else p,ISA.formAt dt base)

def applyAt (pick : Cut → SiteProof w) (dt : File) (h : Mask) (d : Data) (c : Cut) :
    Option (Nat × Cut) := do
  let (k,p,form) ← suggest dt c
  let f := (pick c).frame
  let ys := c.cells.drop (input f k).cells.length
  if fits h d c f k p form ys then some (blocks k form,result f k p ys) else none

variable {pick : Cut → SiteProof w}

theorem applyAt_ok (ok : applyAt pick dt h d c = some (n,t)) :
    Family.advance h d c n = some t := by
  obtain ⟨⟨k,p,form⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i good
  cases hit
  exact fits_ok ((pick c).code k form) good

end M0.Runtime.Reloc.Pattern.Sweep
