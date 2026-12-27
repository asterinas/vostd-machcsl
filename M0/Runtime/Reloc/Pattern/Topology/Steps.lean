import M0.Runtime.Reloc.Pattern.Topology.Boundary
import M0.Runtime.Reloc.Pattern.Sound

/-! One kernel computation for each core name length, including the
initial descent into the map and the cluster. The exit is independent
of the number and names of the preceding core nodes. -/
namespace M0.Runtime.Reloc.Pattern.Topology
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

theorem coreChecked (first : Bool) (form : Form) : checkCore first form = true := by
  cases first <;> cases form <;> kernel_rfl

theorem closeChecked : checkClose = true := by kernel_rfl

variable {p : Params} {h : Family.Mask} {d : Data} {form : Form} {first : Bool}

theorem coreStep (w : d.writable = Child.writable frame)
    (ok : Probe.accepts (reads first form) p h d = true) :
    Family.run h d (pc first) ((input first).eval p) (cost first form) =
      some (headPC,(head (after first)).eval p) := by
  have code := coreChecked first form
  unfold checkCore at code
  generalize cost first form = n at code ⊢
  split at code
  · contradiction
  rename_i pf t hit
  obtain ⟨ret,same⟩ := Bool.and_eq_true_iff.mp code
  have real := run_ok w ok hit
  rw [beq_iff_eq.mp ret, Same.eq (of_decide_eq_true same)] at real
  exact real

theorem closeStep (w : d.writable = Child.writable frame)
    (ok : Probe.accepts closeReads p h d = true) :
    ∃ t, Family.run h d headPC ((head before).eval p) 11 =
      some (frame.ret,t.eval p) ∧ Final t := by
  have code := closeChecked
  unfold checkClose at code
  generalize 11 = n at code ⊢
  split at code
  · contradiction
  rename_i pf t hit
  obtain ⟨ret,ans⟩ := Bool.and_eq_true_iff.mp code
  have real := run_ok w ok hit
  rw [beq_iff_eq.mp ret] at real
  exact ⟨t,real,of_decide_eq_true ans⟩

/-- The cursor advances, while all previously saved slices remain fixed.
These seven equalities suffice to join every register and every stack fact. -/
def Link (a : Slice) (p q : Params) : Prop :=
  a.root.eval p = before.root.eval q ∧
  a.total.eval p = before.total.eval q ∧
  a.cursor.eval p = before.cursor.eval q ∧
  a.left.eval p = before.left.eval q ∧
  Word.eval p ⟨.names,267⟩ = Word.eval q ⟨.names,267⟩ ∧
  Word.eval p ⟨.parentLen,0⟩ = Word.eval q ⟨.parentLen,0⟩ ∧
  Word.eval p ⟨.outer,0⟩ = Word.eval q ⟨.outer,0⟩

instance (a : Slice) (p q : Params) : Decidable (Link a p q) := by
  unfold Link
  infer_instance

theorem join {a : Slice} {q : Params} (ok : Link a p q) :
    (head a).eval p = (head before).eval q := by
  obtain ⟨o,n,c,l,k,m,b⟩ := ok
  simp only [State.eval,head]
  congr 1
  · funext r
    simp only [Bank.eval,bank]
    split <;> simp only [Arg.eval,Arg.literal,Word.const_eval,c,l]
  · simp only [facts,List.map_cons,List.map_nil,Fact.eval,Arg.literal,Word.const_eval,Arg.eval,
      Word.shift_eval,o,n,c,l,k,m,b]

end M0.Runtime.Reloc.Pattern.Topology
