import M0.Certificates.Family.Queries.FindNext.Template

/-! One static machine-code check establishes the return signature at all legal instantiations. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Pattern (Arg Axis Params Fact)
open SkipTail (addr)
open SkipReturn.Search (slot value Context)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window]

namespace Template

def live (x : Template) (i : Fin 13) : Prop :=
  let a := slot x.frame.stack i
  legal a 8 Stack.localBank = true ∧ inStack a 8 = true ∧
    (Pattern.lookup (offset a) 8 x.final.cells).isSome = true ∧
    offset (x.frame.stack+72)+8 ≤ offset a ∧ SkipReturn.Clear x.frame.stack x.frame.cursor a ∧
    Cell.disjoint ⟨offset (x.frame.out+0),8,.lit 0⟩ ⟨offset a,8,.lit 0⟩ = true

def saved (x : Template) (i : Fin 13) (a : PAddr) : Prop :=
  Pattern.lookup (offset (slot x.frame.stack i)) 8 x.final.cells = some (.literal a)

def word (x : Template) (a : PAddr) (arg : Arg) : Prop :=
  legal a 8 Stack.localBank = true ∧ inStack a 8 = true ∧
    Pattern.lookup (offset a) 8 x.final.cells = some arg

/-- The symbolic prologue supplies the live cursor and saved parent frame
to the byte-level comparison for any supported name length. -/
structure Suspended (x : Template) : Prop where
  code : x.piece.checked x.write x.blocks = true
  stack : x.final.state.regs.get 2 = .literal (x.frame.stack+80)
  out : x.final.state.regs.get 8 = .literal x.frame.out
  writable : legal (x.frame.out+0) 8 Stack.localBank = true ∧ inStack (x.frame.out+0) 8 = true ∧
    (List.range 8).all (fun j => lowerStack (offset (x.frame.out+0)+j)) = true
  separate : offset (x.frame.out+0)+8 ≤ offset (x.frame.cursor+0) ∨
    offset (x.frame.cursor+8)+8 ≤ offset (x.frame.out+0)
  all : ∀ i, x.live i
  ra : x.saved 0 SkipReturn.Search.returned
  dst : x.saved 1 x.frame.out
  stream : x.saved 2 x.frame.cursor
  descriptor : x.saved 3 KA.deviceTree
  count : x.saved 5 4
  child : x.saved 6 0x01000000
  path : x.saved 7 x.frame.key.path
  width : x.saved 9 x.frame.key.width
  parentPtr : x.word (slot x.frame.stack 4) (.reg 19)
  parentSize : x.word (slot x.frame.stack 11) (.reg 26)

variable {x : Template} {mask : Mask} {img : Image} {dt : File} {j limit : Nat}

omit [Stack.Window] in
theorem reg (q : Pattern.ISA.Snapshot) (p : Params) {rd : BitVec 5} {a : PAddr}
    (hit : q.state.regs.get rd = .literal a) :
    (q.state.eval p).regs.get rd = .lit a := by
  simp only [Pattern.State.eval,Pattern.Bank.get_eval,hit,Pattern.Bank.literal]

theorem slotAt (p : Params) {a : PAddr} {arg : Arg} (h : x.word a arg) :
    SkipReturn.Slot (x.final.state.eval p).cells a (arg.eval p) :=
  ⟨h.1,h.2.1,Pattern.lookup_ok p h.2.2⟩

private theorem liveAt (p : Params) {i : Fin 13} (h : x.live i) :
    SkipReturn.Search.Live (x.final.state.eval p).cells x.frame.stack x.frame.cursor x.frame.out i := by
  obtain ⟨legal,stack,known,more⟩ := h
  refine ⟨legal,stack,?_,more⟩
  obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp known
  rw [show Reloc.lookup (offset (slot x.frame.stack i)) 8 (x.final.state.eval p).cells =
    some (v.eval p) from Pattern.lookup_ok p hit]
  rfl

private theorem savedAt (p : Params) {i : Fin 13} {a : PAddr} (h : x.saved i a) :
    value (x.final.state.eval p).cells x.frame.stack i = .lit a := by
  unfold value
  rw [show Reloc.lookup (offset (slot x.frame.stack i)) 8 (x.final.state.eval p).cells =
    some ((Arg.literal a).eval p) from Pattern.lookup_ok p h]
  simp only [Option.getD_some,Pattern.Bank.literal]

/-- Every observed load from the shared descriptor remains available
when the caller also supplies the OSTD status byte. -/
private theorem shared {a v : Value} {op : Load} {sp cur out : PAddr}
    (reserve : Bool)
    (hit : fetch (guarded (comparison img dt true) sp cur out) [] op a = some v) :
    fetch (guarded (comparison img dt reserve) sp cur out) [] op a = some v := by
  cases a with
  | reg | ptr => exact hit
  | lit p =>
    rw [Reloc.fetch] at hit ⊢
    split at hit
    · rename_i yes
      rw [ite_eq_left yes]
      exact hit
    rename_i no
    rw [ite_eq_right no]
    cases reserve
    · change Enter.extra dt p op = some v at hit
      change Reloc.Args.extra dt p op = some v
      cases op <;> first | exact hit | cases hit
    exact hit

private theorem observations {p : Params}
    (reserve : Bool)
    (ok : x.piece.accepts p mask (guarded (comparison img dt true) x.frame.stack x.frame.cursor x.frame.out) = true) :
    x.piece.accepts p mask (guarded (comparison img dt reserve) x.frame.stack x.frame.cursor x.frame.out) = true := by
  have source := (Bool.and_eq_true_iff.mp ok).1
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,rfl⟩
  intro bucket mem
  refine List.all_eq_true.mpr ?_
  intro q has
  have read := List.all_eq_true.mp (List.all_eq_true.mp source bucket mem) q has
  simp only [Pattern.Probe.valid,Bool.and_eq_true,decide_eq_true_eq] at read ⊢
  exact ⟨read.1,shared reserve read.2⟩

theorem Suspended.enter (code : x.Suspended)
    (hit : x.applies mask img dt j limit = true) (reserve : Bool) :
    ∃ p, x.frame.ptr.eval p = .ptr (addr j) ∧ x.frame.left.eval p = .lit (addr (limit-j)) ∧
      Family.advance mask (guarded (comparison img dt reserve) x.frame.stack x.frame.cursor x.frame.out)
        (Cut.freeze FindTail.descend (seed x.frame.stack x.frame.cursor x.frame.out x.frame.key j limit))
        x.blocks = some (x.final.cut p) ∧
      Pending (comparison img dt reserve) (x.final.state.eval p).cells
        x.frame.stack x.frame.cursor x.frame.out
        (SkipEnter.Function.callerOf (x.final.state.eval p) FindTail.miss) x.frame.key := by
  unfold applies at hit
  split at hit <;> try contradiction
  rename_i p eq
  obtain ⟨bind,obs⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨ptr,left⟩ := of_decide_eq_true bind
  have path := Piece.correct (s:=x.piece) (p:=p) (d:=guarded (comparison img dt reserve) x.frame.stack x.frame.cursor x.frame.out) code.code (observations reserve obs)
  change Family.advance mask _ (x.frame.initial.cut p) _ = some (x.final.cut p) at path
  rw [Window.initial_eq ptr left] at path
  exact ⟨p,ptr,left,path,⟨⟨rfl,reg _ p code.out,code.writable,code.separate,
      fun i => liveAt p (code.all i),savedAt p code.ra,savedAt p code.dst,
      savedAt p code.stream,savedAt p code.count,savedAt p code.child⟩,
      ⟨savedAt p code.descriptor,savedAt p code.path,savedAt p code.width⟩⟩⟩

end Template

end M0.Runtime.Reloc.Family.Queries.FindNext
