import M0.Runtime.Reloc.Family.Suffix

/-! Check the footprint of the independent resource parser once on
the template. Tokens, node names and property headers are read. Property
payloads are skipped, and the strings block lies beyond the tuple. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def clear (src : File) (stop pos : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    decide ((bank src).outside pos 4) &&
    match Fdt.word src pos with
    | 1 =>
      match Fdt.cstr src (pos+4) (stop-(pos+4)) with
      | none => false
      | some name =>
        decide ((bank src).outside (pos+4) (name.length+1)) &&
          clear src stop (Fdt.align4 (pos+5+name.length)) fuel
    | 2 | 4 => clear src stop (pos+4) fuel
    | 3 =>
      decide ((bank src).outside (pos+4) 8) &&
        clear src stop (Fdt.align4 (pos+12+Fdt.word src (pos+4))) fuel
    | _ => true

def parserLayout (src : File) : Bool :=
  match Fdt.header src with
  | none => false
  | some h => decide (finish src ≤ h.strings) && clear src h.stop h.start ((h.stop-h.start)/4)

namespace Layout
variable {src dt : File} (a : Layout src dt)
include a

theorem header_eq : Fdt.header dt = Fdt.header src := by
  simp only [Fdt.header,a.size,a.hdr 0 (by decide),a.hdr 4 (by decide),a.hdr 8 (by decide),
    a.hdr 12 (by decide),a.hdr 20 (by decide),a.hdr 24 (by decide),a.hdr 32 (by decide),
    a.hdr 36 (by decide)]

theorem string_ok {pos n : Nat} {name : Fdt.Name} (ok : Fdt.cstr src pos n = some name)
    (out : (bank src).outside pos (name.length+1)) : Fdt.cstr dt pos n = some name := by
  induction n generalizing pos name with
  | zero => cases ok
  | succ n ih =>
    rw [Fdt.cstr] at ok ⊢
    rw [a.byte pos (by unfold Hole.outside at *; omega)]
    dsimp only at ok ⊢
    split at ok
    · rename_i eq
      rw [ite_eq_left eq]; exact ok
    · rename_i ne
      rw [ite_eq_right ne]
      obtain ⟨tail,read,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ih read (by simp only [List.length_cons,Hole.outside] at *; omega)]
      rfl

theorem walk_eq (h : Fdt.Header) (strings : finish src ≤ h.strings) (fuel pos : Nat)
    (ok : clear src h.stop pos fuel = true) (stack : List Fdt.Node) (t : Fdt.PartialTree) :
    Fdt.walk dt h pos stack t fuel = Fdt.walk src h pos stack t fuel := by
  induction fuel generalizing pos stack t with
  | zero => rfl
  | succ fuel ih =>
    rw [clear,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨token,rest⟩ := ok
    rw [Fdt.walk.eq_def,Fdt.walk.eq_def,a.word pos token]
    generalize Fdt.word src pos = kind at rest ⊢
    match kind with
    | 1 =>
      cases name : Fdt.cstr src (pos+4) (h.stop-(pos+4)) with
      | none => simp only [name] at rest; contradiction
      | some key =>
        simp only [name,Bool.and_eq_true,decide_eq_true_eq] at rest
        simp only [a.string_ok name rest.1,bind,Option.bind,ih _ rest.2]
    | 2 | 4 => simp only [ih (pos+4) rest]
    | 3 =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
      have size := a.word (pos+4) (by unfold Hole.outside at *; omega)
      have off := a.word (pos+8) (by unfold Hole.outside at *; omega)
      have names (i n : Nat) := a.cstr (i := h.strings + i) (by omega) n
      simp only [size,off,names,ih _ rest.2]
    | 0 | 5 | 6 | 7 | 8 | 9 | _+10 => rfl

theorem parse (ok : parserLayout src = true) : Fdt.parse dt = Fdt.parse src := by
  rw [parserLayout] at ok
  split at ok
  · contradiction
  rename_i h header
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [Fdt.parse,Fdt.parse,a.header_eq,header]
  exact a.walk_eq h ok.1 _ _ ok.2 [] {}

theorem offset (ok : parserLayout src = true) :
    Geometry.DecodeRoute.offset dt = Geometry.DecodeRoute.offset src := by
  rw [Geometry.DecodeRoute.offset,Geometry.DecodeRoute.offset,a.parse ok]

end Layout
end M0.Runtime.Reloc.Family
