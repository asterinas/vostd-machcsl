import M0.Certificates.Family.Queries.FindNext.Ordinary.Prefix

/-! Each probe in the symbolic prologue is either a fixed read or one
of the four bytes of FDT_BEGIN_NODE. The actual cursor is a parameter. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open Pattern (Arg Params)

variable [Stack.Window] {dt : File} {mask : Mask} {d : Data} {j : Nat}

/-- This is evaluated once per caller. Fixed addresses and values must
agree with the linked data. DTB reads must describe the opening tag. -/
def observed (d : Data) : Pattern.Probe → Bool
  | ⟨.lit ⟨.fixed,a⟩,op,.lit ⟨.fixed,x⟩⟩ =>
    decide (fetch d [] op (.lit a) = some (.lit x))
  | ⟨.ptr ⟨.origin,k⟩,.lbu,.lit ⟨.fixed,x⟩⟩ =>
    decide ((k = 0 ∨ k = 1 ∨ k = 2) ∧ x = 0)
  | ⟨.ptr ⟨.origin,k⟩,.lb,.lit ⟨.fixed,x⟩⟩ =>
    decide (k = 3 ∧ x = 1)
  | _ => false

variable {params : Params}

private theorem ptr (op : Load) {v k : PAddr} (pos : params.delta .origin = j)
    (read : Nop.byte mask d [] op (addr j+k) (.lit v)) :
    Pattern.Probe.valid params mask d ⟨.ptr ⟨.origin,k⟩,op,.lit ⟨.fixed,v⟩⟩ = true := by
  have atPos : (Pattern.Word.mk .origin k).eval params = addr j+k := by
    rw [Pattern.Word.eval,pos,BitVec.add_comm];rfl
  have value : (Pattern.Word.mk .fixed v).eval params = v := Pattern.Word.const_eval _ _
  simp only [Pattern.Probe.valid,Arg.eval,atPos,value,Pattern.Probe.allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact read

theorem observed_sound (src : SkipTail.Source d dt) (tag : SkipTail.Word dt mask j 1)
    (pos : params.delta .origin = j) {q : Pattern.Probe} (ok : observed d q = true) :
    Pattern.Probe.valid params mask d q = true := by
  have bytes := SkipTail.bytesFor src [] tag (by decide)
  unfold observed at ok
  split at ok
  · rename_i a op x
    have addr : (Pattern.Word.mk .fixed a).eval params = a := Pattern.Word.const_eval _ _
    have val : (Pattern.Word.mk .fixed x).eval params = x := Pattern.Word.const_eval _ _
    simp only [Pattern.Probe.valid,Arg.eval,addr,val,Pattern.Probe.allowed,Bool.true_and]
    exact ok
  · rename_i k x
    obtain ⟨off,rfl⟩ := of_decide_eq_true ok
    rcases off with rfl|rfl|rfl
    · exact ptr _ pos bytes.2.2.2
    · exact ptr _ pos bytes.1
    exact ptr _ pos bytes.2.1
  · rename_i k x
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    exact ptr _ pos bytes.2.2.1
  contradiction

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
