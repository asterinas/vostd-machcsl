import M0.Certificates.Family.Queries.FindNext.Link

/-! A relocatable name comparison with independent cursor offset and remaining-length parameters. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Pattern (Arg Axis Params Fact)
open SkipTail (addr)
open SkipReturn.Search (slot value Context)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window]

/-- The symbolic cursor carries two independent variables. Only their
lower bounds and the alignment required by the decoded path are fixed. -/
structure Window where
  stack : PAddr
  cursor : PAddr
  out : PAddr
  key : Key
  /-- A word-reading path uses the observed residue. A byte-only
  comparison prefix can vary freely with the cursor. -/
  alignment : Option Nat
  room : Nat

namespace Window

def position (w : Window) : Pattern.Word :=
  match w.alignment with
  | some residue => ⟨.body,addr residue⟩
  | none => ⟨.origin,0⟩

def ptr (w : Window) : Arg := .ptr w.position
def left (w : Window) : Arg := .lit ⟨.remaining,addr w.room⟩

def initial (w : Window) : Pattern.ISA.Snapshot :=
  let s := seed w.stack w.cursor w.out w.key 0 0
  ⟨FindTail.descend,List.ofFn fun i : Fin 32 => Arg.const (s.regs (BitVec.ofFin i)),
    [⟨offset (w.cursor+0),8,w.ptr⟩,⟨offset (w.cursor+8),8,w.left⟩]⟩

open private M0.Runtime.Reloc.Pattern.bindParameters from M0.Certificates.Checks.Instance

/-- This search uses only the cursor and remaining-length axes. The
other offsets are set to zero, independent of the root properties or
string block layout. Both evaluated words must match the input. -/
def parameters (w : Window) (dt : File) (j limit : Nat) : Option Params :=
  let base := (w.alignment.map (fun k => j-k)).getD 0
  let origin := if w.alignment.isNone then j else 0
  M0.Runtime.Reloc.Pattern.bindParameters dt (fun _ => ⟨0,0⟩) 0 0 0
    base 0 (limit-j-w.room) 0 0 0 0 0 origin 0

theorem initial_eq {w : Window} {j limit : Nat} {p : Params}
    (ptr : w.ptr.eval p = .ptr (addr j)) (left : w.left.eval p = .lit (addr (limit-j))) :
    w.initial.cut p = Cut.freeze FindTail.descend (seed w.stack w.cursor w.out w.key j limit) := by
  have r : (w.initial.state.eval p).regs = (seed w.stack w.cursor w.out w.key j limit).regs := by
    funext i
    have hi : i.toNat < 32 := i.isLt
    simp only [initial,Pattern.ISA.Snapshot.state,Pattern.State.eval,Pattern.Bank.eval]
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn,
      Option.getD_some,Arg.const_eval]
    rfl
  have cs : (w.initial.state.eval p).cells = (seed w.stack w.cursor w.out w.key j limit).cells := by
    simp only [initial,Pattern.ISA.Snapshot.state,Pattern.State.eval,List.map_cons,List.map_nil,Fact.eval,ptr,left]
    rfl
  have same : w.initial.state.eval p = seed w.stack w.cursor w.out w.key j limit :=
    congr (congrArg Model.mk r) cs
  rw [Pattern.ISA.Snapshot.cut,same]
  rfl
end Window

/-- The checked instruction path and observed loads are reusable for
every input supplying the same reads at the relocated cursor. -/
structure Template where
  frame : Window
  blocks : Nat
  buckets : List (List Pattern.Probe)
  final : Pattern.ISA.Snapshot

namespace Template

def piece (x : Template) : Piece := ⟨x.frame.initial,x.final,x.buckets,none⟩

def write (x : Template) (i : Nat) :=
  lowerStack i && permit x.frame.stack x.frame.cursor x.frame.out i

def applies (x : Template) (mask : Mask) (img : Image) (dt : File) (j limit : Nat) : Bool :=
  match x.frame.parameters dt j limit with
  | none => false
  | some p =>
    decide (x.frame.ptr.eval p = .ptr (addr j) ∧ x.frame.left.eval p = .lit (addr (limit-j))) &&
      x.piece.accepts p mask (guarded (comparison img dt true) x.frame.stack x.frame.cursor x.frame.out)

end Template

end M0.Runtime.Reloc.Family.Queries.FindNext
