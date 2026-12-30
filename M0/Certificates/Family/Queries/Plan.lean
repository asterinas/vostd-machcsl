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
accepted input. Traversal and ISA plans can share the same search
when each checks its own mask. The proof is erased during evaluation. -/
structure Plan [Stack.Window] (dt : File) (d : Data) (n : Nat) (mask : Mask := scanMask dt) where
  apply : Cut → Option Cut
  sound : ∀ {c t}, apply c = some t → Family.advance mask d c n = some t

namespace Plan
variable [w : Stack.Window] {dt : File} {d : Data} {m n : Nat}

def seq {mask : Mask} (a : Plan dt d m mask) (b : Plan dt d n mask) : Plan dt d (m+n) mask where
  apply c := (a.apply c).bind b.apply
  sound := by
    intro c t h
    obtain ⟨q,h₁,h₂⟩ := Option.bind_eq_some_iff.mp h
    rw [advance_split,a.sound h₁,Option.bind_some]
    exact b.sound h₂

def length {mask : Mask} (a : Plan dt d m mask) (e : m = n) : Plan dt d n mask where
  apply := a.apply
  sound h := e ▸ a.sound h

def fail {mask : Mask} : Plan dt d n mask where
  apply _ := none
  sound := by intros; contradiction

def fixed (a : Checked w d.writable n) (p : Params) : Plan dt d n where
  apply c := if ISA.same c (a.piece.initial.cut p) &&
      a.piece.accepts p (scanMask dt) d then some (a.piece.final.cut p) else none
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
def sweepWith (link : LinkProof pick) (x : Names) (bridge : Plan dt d 114) :
    Plan dt d (traversal x) :=
  if h : x.cpus ≠ [] ∧ x.cores ≠ [] then
    (((nodes link .cpu x.cpus).seq bridge).seq (nodes link .core x.cores)).length (by
      have := four (k := .cpu) h.1
      have := four (k := .core) h.2
      unfold traversal
      omega)
  else fail

def sweep (link : LinkProof pick) (x : Names) (bridge : Checked w d.writable 114)
    (p : Params) : Plan dt d (traversal x) :=
  sweepWith link x (fixed bridge p)

end Plan

/-- Coordinates of the variable portions of the file. Constants are
relative to the single-CPU layout used to generate the pieces. None
of these predictions is trusted by the soundness theorem. -/
structure Bindings where
  normal : Params
  bridge : Params
  soc : Params

/-- The last parent property and the last child property leave
independent slices in the stack when the root lookup restarts. -/
private def withParent (p : Params) (field : PropertyInfo) (mapTail : Nat) : Params :=
  { p with
    delta := fun
      | .payload => min field.value.len (2^32-512)
      | .tail => min field.value.off (2^32-512)
      | .tailRoom => min field.key.bytes.length (2^32-512)
      | .priorRoom => min mapTail (2^32-512)
      | a => p.delta a
    bound := by
      intro a
      cases a <;> first | exact p.bound _ | exact Nat.min_le_right _ _
    aligned := by
      rintro _ (rfl|rfl)
      · exact p.aligned _ (.inl rfl)
      · exact p.aligned _ (.inr rfl) }

def bindings (dt : File) (x : Names) : Option Bindings := do
  let loc ← x.positions
  -- Use the minimum nested compatible size as the origin. Its
  -- payload can also be shorter than the QEMU sizing example.
  let mapShift := loc.mapStart - 920
  let tailShift := loc.mapEnd - 988
  let mapTail := loc.mapEnd - 28
  let prior := x.cpus.dropLast.foldl (fun pos _ => controllerEnd dt pos)
    (Fdt.word dt 8 + firstChild dt)
  let strings := Fdt.word dt 12 - namesBase
  -- Only the optional batching hints need the last two properties.
  -- The general reservation proof keeps the untouched frame itself.
  let parent := loc.fields.getLast?.getD default
  let field := loc.last?.getD default
  -- The lengths before and after the chosen node can vary
  -- independently. At the CPU-map boundary use the whole remainder.
  -- The ordinary cache covers the three reference devices. The bridge
  -- must also work with no intervening devices and a short chosen list.
  let extra := Fdt.word dt 12 - 436 - loc.mapEnd
  let bridgeExtra := Fdt.word dt 12 - 36 - loc.mapEnd
  let socExtra := Fdt.word dt 12 - 16 - loc.propStart
  let normal ← parameters dt mapTail strings extra 0 0 0 mapShift field.value.len
    field.value.off field.key.bytes.length
  let bridge ← parameters dt mapShift strings (tailShift-mapShift+bridgeExtra) 0 0 0 0
    field.value.off mapTail bridgeExtra
  let soc ← parameters dt ((loc.propStart - 448) / 8 * 8) strings socExtra 0 0 0 mapShift field.value.len
    field.value.off field.key.bytes.length
  return ⟨normal,bridge.previous dt prior,withParent (soc.previous dt field.key.pos) parent mapTail⟩

end M0.Runtime.Reloc.Family.Queries
