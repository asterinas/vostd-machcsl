import M0.DeviceTree.Format.Lexical

/-! The v17 envelope used by this checker. It uses the existing exact
file-size convention, the recommended block order, and last compatible
version 16. Unused bytes between the blocks remain unconstrained. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

structure Region where
  base : Nat
  size : Nat

def regionAt (dt : File) (j : Nat) : Region := ⟨be dt j 8,be dt (j+8) 8⟩

def Region.terminal (r : Region) : Bool := r.base == 0 && r.size == 0

def Region.separate (a b : Region) : Bool :=
  a.size == 0 || b.size == 0 || a.base + a.size ≤ b.base || b.base + b.size ≤ a.base

/-- Each nonterminal entry must lie in the 64-bit address space and
be disjoint from every later entry. Adjacent intervals are allowed. -/
def regions (dt : File) (stop j : Nat) : Nat → Option (List Region)
  | 0 => none
  | fuel+1 =>
    if j+16 ≤ stop then
      let r := regionAt dt j
      if r.terminal then some []
      else do
        let tail ← regions dt stop (j+16) fuel
        guard (r.base + r.size ≤ 2^64 ∧ tail.all r.separate)
        return r :: tail
    else none

inductive MapAt (dt : File) (stop : Nat) : Nat → List Region → Prop where
  | endMap {pos : Nat} (fits : pos+16 ≤ stop) (zero : (regionAt dt pos).terminal = true) :
      MapAt dt stop pos []
  | cons {pos : Nat} {rs : List Region} (fits : pos+16 ≤ stop)
      (entry : (regionAt dt pos).terminal = false)
      (bounded : (regionAt dt pos).base + (regionAt dt pos).size ≤ 2^64)
      (free : rs.all (regionAt dt pos).separate = true)
      (later : MapAt dt stop (pos+16) rs) :
      MapAt dt stop pos (regionAt dt pos :: rs)

variable {stop : Nat} {rs : List Region}

theorem regions_sound (ok : regions dt stop j n = some rs) : MapAt dt stop j rs := by
  induction n generalizing j rs with
  | zero => cases ok
  | succ n ih =>
    rw [regions] at ok
    split at ok
    · rename_i fits
      dsimp only at ok
      split at ok
      · rename_i terminal
        cases ok
        exact .endMap fits terminal
      rename_i more
      obtain ⟨tail,rest,accepted⟩ := Option.bind_eq_some_iff.mp ok
      simp only [guard] at accepted
      split at accepted
      · rename_i valid
        cases accepted
        exact .cons fits (Bool.eq_false_iff.mpr more) valid.1 valid.2 (ih rest)
      cases accepted
    cases ok

theorem MapAt.regions_eq (h : MapAt dt stop j rs) (room : stop-j < (n+1)*16) :
    regions dt stop j n = some rs := by
  induction h generalizing n with
  | endMap fits zero =>
    cases n with
    | zero => omega
    | succ n => simp [regions,fits,zero]
  | cons fits entry bounded free later ih =>
    cases n with
    | zero => omega
    | succ n =>
      have rest := ih (n := n) (by omega)
      rw [regions,ite_eq_left fits]
      simp only [entry,Bool.false_eq_true,ite_false,rest,bind,Option.bind_some,guard,
        ite_eq_left (And.intro bounded free),pure]

theorem regions_iff :
    regions dt stop j ((stop-j)/16) = some rs ↔ MapAt dt stop j rs :=
  ⟨regions_sound,fun h => h.regions_eq (by omega)⟩

theorem MapAt.disjoint (h : MapAt dt stop j rs) :
    rs.Pairwise (fun a b => a.separate b = true) := by
  induction h with
  | endMap => exact .nil
  | cons _ _ _ free _ ih => exact .cons (List.all_eq_true.mp free) ih

/-- An empty strings block is valid for a tree without properties.
Offsets of all referenced keys are checked separately by the token reader. -/
def envelope (dt : File) (h : Header) : Bool :=
  word dt 24 == 16 && 40 ≤ word dt 16 && word dt 16 % 8 == 0 &&
    (h.stringsEnd == h.strings || dt.byte (h.stringsEnd-1) == 0)

end M0.Runtime.Fdt.Format
