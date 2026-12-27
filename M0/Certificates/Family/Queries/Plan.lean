import M0.Certificates.Family.Queries.Link

/-! Compositional file checks for the compiled searches. A successful
check supplies an equality with the original masked run, including its
exact block count. Failure to fit a layout has no semantic implication. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

open Pattern.Sweep

/-- A partial calculation of a boundary state with a proof for every
accepted input. The proof is erased when evaluating the checks. -/
structure Plan [Stack.Window] (dt : File) (d : Data) (n : Nat) where
  apply : Cut → Option Cut
  sound : ∀ {c t}, apply c = some t → Family.advance (scanMask dt) d c n = some t

namespace Plan
variable [w : Stack.Window] {dt : File} {d : Data} {m n : Nat}

def seq (a : Plan dt d m) (b : Plan dt d n) : Plan dt d (m+n) where
  apply c := (a.apply c).bind b.apply
  sound := by
    intro c t h
    obtain ⟨q,h₁,h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [advance_split,a.sound h₁,Option.bind_some]
    exact b.sound h₂

def length (a : Plan dt d m) (e : m = n) : Plan dt d n where
  apply := a.apply
  sound h := e ▸ a.sound h

def fail : Plan dt d n where
  apply _ := none
  sound := by intros; contradiction

def fixed (a : Checked w d.writable n) (p : Params) : Plan dt d n where
  apply c := if ISA.same c (a.piece.initial.cut p) &&
      Pattern.Probe.accepts a.piece.reads p (scanMask dt) d then some (a.piece.final.cut p) else none
  sound := by
    intro c t h
    split at h <;> try contradiction
    rename_i check
    obtain ⟨input,obs⟩ := Bool.and_eq_true_iff.mp check
    cases h
    rw [ISA.same_eq input]
    exact Piece.correct a.code obs

variable {pick : Cut → SiteProof w}

def one (link : LinkProof pick) (k : Kind) (f : Form) (more : Bool) :
    Plan dt d (blocks k f + if more then 4 else 0) where
  apply := sibling pick dt d k f more
  sound := sibling_ok link

omit w in
theorem four {k : Kind} {xs : List Form} (h : xs ≠ []) : 4 ≤ visits k xs := by
  cases xs with
  | nil => contradiction
  | cons => simp only [visits,List.map_cons,List.sum_cons]; omega

def nodes (link : LinkProof pick) (k : Kind) :
    (xs : List Form) → Plan dt d (visits k xs - 4)
  | [] => fail
  | x::xs =>
    if h : xs = [] then
      (one link k x false).length (by subst xs; simp [visits])
    else
      ((one link k x true).seq (nodes link k xs)).length (by
        have low := four (k := k) h
        have eq : visits k (x::xs) = blocks k x + 4 + visits k xs := rfl
        change blocks k x + 4 + (visits k xs - 4) = _
        omega)

/-- Between the two lists the binary descends through cpu-map/cluster0. -/
def sweep (link : LinkProof pick) (x : Names) (bridge : Checked w d.writable 114)
    (p : Params) : Plan dt d (traversal x) :=
  if h : x.cpus ≠ [] ∧ x.cores ≠ [] then
    (((nodes link .cpu x.cpus).seq (fixed bridge p)).seq (nodes link .core x.cores)).length (by
      have := four (k := .cpu) h.1
      have := four (k := .core) h.2
      unfold traversal
      omega)
  else fail

end Plan

/-- Coordinates of the variable portions of the file. Constants are
relative to the single-CPU layout used to generate the pieces. None
of these predictions is trusted by the soundness theorem. -/
structure Bindings where
  normal : Params
  bridge : Params
  between : Params

def bindings (dt : File) (x : Names) : Option Bindings := do
  let mapShift := (x.cpus.length - 1) * 400
  let tailShift := mapShift + (x.cores.length - 1) * 32
  let namesShift := Fdt.word dt 12 - 3908
  let strings := 2368 + namesShift
  let extra := namesShift - tailShift
  let irq := Fdt.word dt (3660 + tailShift) - 16
  let normal ← parameters (1064+tailShift) strings extra 0 0 0 mapShift irq (tailShift + irq)
  let bridge ← parameters mapShift strings (namesShift-mapShift) 0 0 0 0 0 (1064+tailShift) extra
  let between ← parameters (3664+tailShift + irq) strings irq 0 0 0 0 extra (1064+tailShift)
  return ⟨normal,bridge,between⟩

end M0.Runtime.Reloc.Family.Queries
