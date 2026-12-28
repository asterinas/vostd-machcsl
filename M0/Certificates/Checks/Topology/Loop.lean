import M0.Certificates.Checks.Topology.Steps
import M0.Certificates.Checks.Instance

/-! Composition by induction on a list of core names. Cursor and length
equalities are checked against the file at entry and exit. Only immutable
reads and seven quantities at the recursion boundary have to be checked
for each additional core. -/
namespace M0.Runtime.Reloc.Pattern.Topology
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

def data (img : Image) (dt : File) := raw dt (roBytes img) (Child.writable frame)

def bindAt (dt : File) (s : Child.Step) (first : Bool) (pos : Nat) : Option Params :=
  let root := Fdt.word dt 8 + s.pos
  let cur := Fdt.word dt 8 + pos
  let name := cur + (if first then 36 else 8)
  parameters dt (if first then cur else cur-12) (Fdt.word dt 12 - 4) (Fdt.word dt 36 - pos - (if first then mapRoom else coreRoom))
    (dt.byte name - 1) (dt.byte (name+1) - 1) (dt.byte (name+2) - 1)
    (Fdt.word dt 8 + s.parent) (Fdt.word dt 36 - s.parent) root (Fdt.word dt 36 - s.pos)

def Initial (p : Params) (dt : File) (s : Child.Step) :=
  Arg.eval p (.ptr ⟨.body,0⟩) = Child.ptr dt s.pos ∧
  Arg.eval p (.lit ⟨.remaining,mapRoom⟩) = Child.len dt s.pos ∧
  Arg.eval p (.ptr ⟨.outer,0⟩) = Child.ptr dt s.parent ∧
  Arg.eval p (.lit ⟨.parentLen,0⟩) = Child.len dt s.parent

def Returns (p : Params) (dt : File) (s : Child.Step) :=
  Arg.eval p (.ptr ⟨.body,20⟩) = Child.ptr dt s.stop ∧
  Arg.eval p (.lit ⟨.remaining,coreRoom - 8⟩) = Child.len dt s.stop ∧
  Arg.eval p (.ptr ⟨.origin,4⟩) = .ptr (Ascii.idx (s.name dt)) ∧
  (7 : PAddr) = Ascii.idx s.length ∧
  Arg.eval p (.ptr ⟨.origin,12⟩) = Child.ptr dt s.props ∧
  Arg.eval p (.lit ⟨.originalLen,-12⟩) = Child.len dt s.props

instance (p : Params) (dt : File) (s : Child.Step) : Decidable (Initial p dt s) := by
  unfold Initial; infer_instance
instance (p : Params) (dt : File) (s : Child.Step) : Decidable (Returns p dt s) := by
  unfold Returns; infer_instance

variable {p : Params} {dt : File} {s : Child.Step} {img : Image} {t : State}

theorem atStart (ok : Initial p dt s) :
    (start frame mapRoom).eval p = Child.start frame s dt := by
  obtain ⟨a,b,c,d⟩ := ok
  simp only [State.eval,start,Child.start,Child.regs,Bank.set_eval,Bank.literal,
    List.map_cons,List.map_nil,Fact.eval,a,b,c,d]
  erw [Bank.set_eval p Arg.reg,Bank.literal]
  rfl

theorem atEnd (ok : Returns p dt s) (ans : Final t) : Child.Answer frame s dt (t.eval p) := by
  obtain ⟨stop,left,name,len,props,rest⟩ := ok
  obtain ⟨ra,sp,gp,tp,s0,s1,s2,sx,a,b,c,d,e,i,j⟩ := ans
  unfold Child.Answer Child.Saved
  simp only [State.eval,Bank.get_eval,ra,sp,gp,tp,s0,s1,s2,Bank.literal,
    lookup_ok p a,lookup_ok p b,lookup_ok p c,lookup_ok p d,lookup_ok p e,
    lookup_ok p i,lookup_ok p j,stop,left,name,len,props,rest,true_and]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_⟩,trivial⟩
  intro k lo hi
  rw [sx k lo hi]
  rfl

theorem run_append {d : Data} {h : Family.Mask} {a b c : PAddr} {x y z : Model} {n k : Nat}
    (one : Family.run h d a x n = some (b,y)) (two : Family.run h d b y k = some (c,z)) :
    Family.run h d a x (n+k) = some (c,z) := by
  induction n generalizing a x with
  | zero => cases one; rw [Nat.zero_add]; exact two
  | succ n ih =>
    rw [Family.run] at one
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp one
    rw [Nat.succ_add,Family.run,step,Option.bind_some]
    exact ih rest

def total : Bool → List Form → Nat
  | _, [] => 11
  | first, f::fs => cost first f + total false fs

def loop (img : Image) (dt : File) (s : Child.Step) :
    Bool → Nat → Params → List Form → Bool
  | first, _, p, [] =>
    !first && Probe.accepts closeReads p (Family.scanMask dt) (data img dt) &&
      decide (Returns p dt s)
  | first, j, p, f::fs =>
    let k := j + width first
    match bindAt dt s false k with
    | none => false
    | some q =>
      Probe.accepts (reads first f) p (Family.scanMask dt) (data img dt) &&
      decide (Link (after first) p q) && loop img dt s false k q fs

theorem loop_ok {first : Bool} {pos : Nat} {fs : List Form}
    (ok : loop img dt s first pos p fs = true) :
    ∃ u, Family.run (Family.scanMask dt) (data img dt) (pc first) ((input first).eval p)
      (total first fs) = some (frame.ret,u) ∧ Child.Answer frame s dt u := by
  induction fs generalizing first pos p with
  | nil =>
    simp only [loop,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,reads⟩,ret⟩ := ok
    obtain ⟨u,steps,ans⟩ := closeStep rfl reads
    exact ⟨u.eval p,steps,atEnd ret ans⟩
  | cons f fs ih =>
    rw [loop] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨reads,link⟩,rest⟩ := ok
    obtain ⟨u,tail,ans⟩ := ih rest
    have step := coreStep rfl reads
    rw [join link] at step
    exact ⟨u,run_append step tail,ans⟩

end M0.Runtime.Reloc.Pattern.Topology
