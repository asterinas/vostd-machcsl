import M0.Certificates.Family.Substitution
import M0.Certificates.Family.Queries.Plan

/-! Instantiate the free register variables of an instruction proof and
preserve the caller's other stack cells. A substituted variable can
represent any symbolic value, including a relocatable file pointer. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

def Independent (d : Data) := ∀ σ, Substitution.Fixed σ d

private theorem record_fixed (dt : File) (σ : Regs) (a : PAddr) (op : Load) (x : Value)
    (h : record dt a op = some x) : Substitution.value σ x = x := by
  cases op <;> simp only [record] at h <;> try contradiction
  all_goals
    split at h
    · cases h; rfl
    split at h
    · cases h; rfl
    cases h

theorem raw_independent (dt : File) (ro : Bytes) (write : Nat → Bool) :
    Independent (raw dt ro write) :=
  fun σ a op x h => record_fixed dt σ a op x h

theorem discover_independent (img : Image) (dt : File) : Independent (Discover.data img dt) := by
  intro σ a op x h
  change Enter.extra dt a op = some x at h
  cases op <;> simp only [Enter.extra] at h
  all_goals try exact record_fixed _ _ _ _ _ h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  exact record_fixed _ _ _ _ _ h

theorem arguments_independent (img : Image) (dt : File) : Independent (Args.data img dt) := by
  intro σ a op x h
  change Args.extra dt a op = some x at h
  cases op
  case lb =>
    simp only [Args.extra] at h
    split at h
    · cases h; rfl
    contradiction
  case lbu => exact discover_independent img dt σ a .lbu x h
  case lh => exact discover_independent img dt σ a .lh x h
  case lhu => exact discover_independent img dt σ a .lhu x h
  case lw => exact discover_independent img dt σ a .lw x h
  case lwu => exact discover_independent img dt σ a .lwu x h
  case ld => exact discover_independent img dt σ a .ld x h

namespace Piece

def instantiate (p : Params) (σ : Regs) (b : ISA.Snapshot) : Model :=
  Substitution.model σ (b.state.eval p)

def attach (p : Params) (σ : Regs) (b : ISA.Snapshot) (ys : Cells) :=
  let s := instantiate p σ b
  Cut.freeze b.pc {s with cells := s.cells ++ ys}

variable [w : Stack.Window] {p : Params} {σ : Regs} {d : Data} {h : Mask}
  {u : Nat → Bool} {s : Piece} {n : Nat} {ys : Cells}

theorem instantiate_run (code : s.checked u n = true) (fixed : Substitution.Fixed σ d)
    (obs : s.accepts p h {d with writable := u} = true) :
    Family.run h {d with writable := u} s.initial.pc (instantiate p σ s.initial) n =
      some (s.final.pc,instantiate p σ s.final) := by
  unfold checked at code
  split at code <;> try contradiction
  rename_i pf state hit
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  have rr := Path.run_ok (u := u) rfl obs valid hit
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  exact Substitution.run σ (d := {d with writable := u}) fixed rr

theorem attach_run (code : s.checked u n = true) (fixed : Substitution.Fixed σ d)
    (allow : Frame.Allows d u)
    (fits : Frame.covers u (instantiate p σ s.initial).cells (instantiate p σ s.final).cells ys = true)
    (obs : s.accepts p h {d with writable := u} = true) :
    Family.advance h d (attach p σ s.initial ys) n =
      some (attach p σ s.final (ys.filter (Frame.outside u))) := by
  have large := Frame.extend allow fits (instantiate_run code fixed obs)
  unfold Family.advance attach
  dsimp only
  rw [Cut.thaw]
  change (Family.run h d s.initial.pc _ n).map _ = _
  rw [large]
  rfl

end Piece

/-- The caller supplies bindings, not a trace. Check the complete entry
state, permission for each load and the footprint of the writes. -/
def Plan.framed [w : Stack.Window] {dt : File} {d : Data} {u : Nat → Bool} {n : Nat}
    (a : Checked w u n) (p : Params) (args : Cut → Regs)
    (fixed : Independent d) (allow : Frame.Allows d u) : Plan dt d n where
  apply c :=
    let b := a.piece
    let σ := args c
    let ys := c.cells.drop b.initial.cells.length
    if ISA.same c (Piece.attach p σ b.initial ys) &&
        Frame.covers u (Piece.instantiate p σ b.initial).cells (Piece.instantiate p σ b.final).cells ys &&
        b.accepts p (scanMask dt) {d with writable := u}
    then some (Piece.attach p σ b.final (ys.filter (Frame.outside u)))
    else none
  sound := by
    intro c t eq
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i ok
    obtain ⟨ab,obs⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨start,cover⟩ := Bool.and_eq_true_iff.mp ab
    cases eq
    exact (congrArg (fun c => Family.advance (scanMask dt) d c n) (ISA.same_eq start)).trans
      (Piece.attach_run a.code (fixed _) allow cover obs)

end M0.Runtime.Reloc.Family.Queries
