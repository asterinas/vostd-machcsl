import M0.Runtime.Reloc.Pattern.Sound
import M0.Runtime.Reloc.Pattern.Checked

/-! Bind the symbolic parameters to the actual input and output of a
child call. All guesses, including the length and both cursor positions,
are checked by equality against the existing file-based definitions. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768


/-- The descriptor offsets and remaining lengths need not be tied to a
particular CPU count or even to an index in a list. -/
def parameters (base names left digit second third outer count : Nat)
    (origin originalLen : Nat := 0) : Option Params :=
  if h : base ≤ 2^32-512 ∧ names ≤ 2^32-2048 ∧ left ≤ 2^32-512 ∧ digit ≤ 126 ∧
      outer ≤ 2^32-512 ∧ count ≤ 2^32-512 ∧ base % 8 = 0 ∧ names % 8 = 0 then
    some {
      delta := fun
        | .fixed => 0
        | .body => base
        | .names => names
        | .remaining => left
        | .negative => 2^32-512-left
        | .negativeNames => 2^32-512-names
        | .digit => digit
        | .second => min second 126
        | .third => min third 126
        | .outer => outer
        | .parentLen => count
        | .origin => min origin (2^32-512)
        | .originalLen => min originalLen (2^32-512)
      bound := by
        intro a
        cases a
        · exact Nat.le_refl 0
        · exact h.1
        · exact h.2.1
        · exact h.2.2.1
        · exact Nat.sub_le _ _
        · exact h.2.2.2.1
        · exact Nat.min_le_right _ _
        · exact Nat.min_le_right _ _
        · exact h.2.2.2.2.1
        · exact h.2.2.2.2.2.1
        · exact Nat.min_le_right _ _
        · exact Nat.min_le_right _ _
        · exact Nat.sub_le _ _
      zero := rfl
      aligned := by
        rintro _ (rfl|rfl)
        · exact h.2.2.2.2.2.2.1
        · exact h.2.2.2.2.2.2.2
      opposite := Nat.add_sub_of_le h.2.2.1
      oppositeNames := Nat.add_sub_of_le (by omega : names ≤ 2^32-512) }
  else none

def propose (dt : File) (s : Child.Step) : Option Params :=
  let base := Fdt.word dt 8 + s.pos
  parameters base (Fdt.word dt 12 - 4) (Fdt.word dt 36 - s.pos - 512)
    (dt.byte (base+8) - 1) (dt.byte (base+9) - 1) (dt.byte (base+10) - 1)
    (Fdt.word dt 8 + s.parent) (Fdt.word dt 36 - s.parent)

def Bound (form : Form) (p : Params) (dt : File) (s : Child.Step) : Prop :=
  s.blocks = form.blocks ∧
  Arg.eval p (.ptr ⟨.body,0⟩) = Child.ptr dt s.pos ∧
  Arg.eval p (.lit ⟨.remaining,512⟩) = Child.len dt s.pos ∧
  Arg.eval p (.ptr ⟨.outer,0⟩) = Child.ptr dt s.parent ∧
  Arg.eval p (.lit ⟨.parentLen,0⟩) = Child.len dt s.parent ∧
  Arg.eval p (.ptr ⟨.body,400⟩) = Child.ptr dt s.stop ∧
  Arg.eval p (.lit ⟨.remaining,112⟩) = Child.len dt s.stop ∧
  Arg.eval p (.ptr ⟨.body,4⟩) = .ptr (Ascii.idx (s.name dt)) ∧
  Ascii.idx form.length = Ascii.idx s.length ∧
  Arg.eval p (.ptr ⟨.body,12⟩) = Child.ptr dt s.props ∧
  Arg.eval p (.lit ⟨.remaining,500⟩) = Child.len dt s.props

instance (form : Form) (p : Params) (dt : File) (s : Child.Step) : Decidable (Bound form p dt s) := by
  unfold Bound
  infer_instance

variable {form : Form} {p : Params} {dt : File} {s : Child.Step} {t : State} {f : Child.Frame}

theorem start_eq (h : Bound form p dt s) (f : Child.Frame) :
    (start f).eval p = Child.start f s dt := by
  obtain ⟨_,a,b,c,d,_⟩ := h
  simp only [State.eval,start,Child.start,Child.regs,Bank.set_eval,Bank.literal,
    List.map_cons,List.map_nil,Fact.eval,a,b,c,d]
  erw [Bank.set_eval p Arg.reg,Bank.literal]
  rfl

theorem answer_ok (h : Bound form p dt s) (ans : Answer form f t) : Child.Answer f s dt (t.eval p) := by
  obtain ⟨_,_,_,_,_,stop,left,name,len,props,rest⟩ := h
  obtain ⟨ra,sp,gp,tp,s0,s1,s2,sx,a,b,c,d,e,i,j⟩ := ans
  unfold Child.Answer Child.Saved
  simp only [State.eval,Bank.get_eval,ra,sp,gp,tp,s0,s1,s2,Bank.literal,
    lookup_ok p a,lookup_ok p b,lookup_ok p c,lookup_ok p d,lookup_ok p e,
    lookup_ok p i,lookup_ok p j,stop,left,name,len,props,rest,true_and]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_⟩,trivial⟩
  intro k lo hi
  rw [sx k lo hi]
  rfl

def fits (img : Image) (dt : File) (first : Bool) (s : Child.Step) : Bool :=
  match Form.ofLength s.length, propose dt s with
  | some form, some p => decide (Bound form p dt s) && Probe.accepts (Probe.cpu form) p (Family.scanMask dt)
      (raw dt (roBytes img) (Child.writable (Child.counting first)))
  | _, _ => false

theorem child_ok {img : Image} {first : Bool} (ok : fits img dt first s = true) :
    Family.child img dt (Child.counting first) s = true := by
  unfold fits at ok
  split at ok <;> try contradiction
  rename_i form p _ _
  obtain ⟨test,reads⟩ := Bool.and_eq_true_iff.mp ok
  have h := of_decide_eq_true test
  have code := checked form first
  unfold check at code
  generalize hn : form.blocks = n at code
  dsimp only at code
  split at code
  · contradiction
  rename_i pc t hit
  have real := run_ok (writable := Child.writable (Child.counting first)) rfl reads hit
  rw [start_eq h] at real
  obtain ⟨ret,ans⟩ := Bool.and_eq_true_iff.mp code
  rw [Family.child,h.1,hn,real]
  exact Bool.and_eq_true_iff.mpr ⟨ret,decide_eq_true (answer_ok h (of_decide_eq_true ans))⟩

end M0.Runtime.Reloc.Pattern
