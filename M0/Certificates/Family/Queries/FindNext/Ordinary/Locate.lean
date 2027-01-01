import M0.Certificates.Family.Queries.FindNext.Ordinary.Delimiter

/-! A byte-level witness for the first '@' within the name, or absence of
such a delimiter. The suffix itself never participates in a bare-key match. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open ByteScan (Storage Loop Result search)

def position : Result → Option Nat
  | .hit n _ => some n
  | .miss _ => none

def marker (d : Data) (j size : Nat) :=
  position (search d.text (Loop.split 64).test (j+4) size)

def segment (d : Data) (j size : Nat) := (marker d j size).getD size

def atMarker : Option Nat → PAddr
  | some _ => rv_pc% KA.splitNext [53]
  | none => rv_pc% KA.splitNext [73]

structure Located (s : Model) (r : Regs) (w : Window) (j size : Nat) (k : Option Nat) : Prop
    extends PatternByte s r w j size where
  mark : ∀ i, k = some i → s.regs.get 11 = .lit (addr i)

section
omit [Stack.Window]

theorem found (data : Bytes)
    (h : position (search data (Loop.split 64).test j size) = some k) :
    k < size ∧ data (j+k) = 64 := by
  induction size generalizing j k with
  | zero => contradiction
  | succ n ih =>
    rw [search] at h
    dsimp only at h
    split at h
    · rename_i eq
      cases h
      refine ⟨by omega,?_⟩
      change ((64 : PAddr) == (data j).setWidth 64) = true at eq
      have same := congrArg BitVec.toNat ((beq_iff_eq.mp eq).symm)
      apply BitVec.eq_of_toNat_eq
      simp at same ⊢
      rwa [Nat.mod_eq_of_lt (show (data j).toNat < 18446744073709551616 from by omega)] at same
    split at h
    · contradiction
    cases eq : search data (Loop.split 64).test (j+1) n with
    | miss _ => rw [eq] at h;contradiction
    | hit i x =>
      rw [eq] at h
      cases h
      obtain ⟨lt,read⟩ := ih (j:=j+1) (k:=i) (by rw [eq];rfl)
      exact ⟨by omega,by rwa [show j+(i+1) = j+1 + i by omega]⟩

theorem marked (h : marker d j size = some k) :
    k < size ∧ d.text (j+4+k) = 64 :=
  found d.text h

theorem segment_le (d : Data) (j size : Nat) : segment d j size ≤ size := by
  unfold segment
  cases eq : marker d j size with
  | none => exact Nat.le_refl _
  | some k => exact Nat.le_of_lt (marked eq).1

end

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
