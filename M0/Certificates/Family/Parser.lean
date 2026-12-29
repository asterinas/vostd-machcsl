import M0.Certificates.Family.Suffix

/-! Check the footprint of the independent resource parser once on
the template. Tokens, node names and property headers are read. Property
payloads are skipped apart from the two root width cells. The strings
block lies beyond all variable fields. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def Mask.before (mask : Mask) (endPos : Nat) : Prop :=
  mask.ram.start + mask.ram.size ≤ endPos ∧
    ∀ p ∈ mask.fields, p.start+p.size ≤ endPos

instance (m : Mask) (e : Nat) : Decidable (m.before e) := by unfold Mask.before; infer_instance

theorem Mask.part {m : Mask} {i n j k : Nat} (ok : m.outside i n)
    (left : i ≤ j) (right : j+k ≤ i+n) : m.outside j k := by
  have sub (p : Hole) (good : p.outside i n) : p.outside j k := by
    unfold Hole.outside at *
    omega
  exact ⟨sub _ ok.1,fun p hp => sub _ (ok.2 p hp)⟩

def clear (mask : Mask) (src : File) (stop pos : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    decide (mask.outside pos 4) &&
    match Fdt.word src pos with
    | 1 =>
      match Fdt.cstr src (pos+4) (stop-(pos+4)) with
      | none => false
      | some name =>
        decide (mask.outside (pos+4) (name.length+1)) &&
          clear mask src stop (Fdt.align4 (pos+5+name.length)) fuel
    | 2 | 4 => clear mask src stop (pos+4) fuel
    | 3 =>
      decide (mask.outside (pos+4) 8) &&
        clear mask src stop (Fdt.align4 (pos+12+Fdt.word src (pos+4))) fuel
    | _ => true

def Mask.fixed (mask : Mask) (node : Fdt.Node) (key : String) : Bool :=
  match node.get key with
  | none => true
  | some p => decide (mask.outside p.off p.len)

def parserClear (mask : Mask) (src : File) : Bool :=
  ((Fdt.parse src).all fun t =>
    mask.fixed t.root "#address-cells" && mask.fixed t.root "#size-cells") &&
  match Fdt.header src with
  | none => false
  | some h => decide (mask.before h.strings) && clear mask src h.stop h.start ((h.stop-h.start)/4)

def parserLayout (src : File) := parserClear ⟨bank src,[]⟩ src

namespace Agreement
variable {src dt : File} {mask : Mask} (a : Agreement mask src dt)
include a

theorem byte (j : Nat) (out : mask.outside j 1) : dt.byte j = src.byte j := by
  by_cases lt : j < src.size
  · exact a.bytes j lt out
  · simp only [Binary.File.byte,a.size,ite_eq_right lt]

theorem word (j : Nat) (out : mask.outside j 4) : Fdt.word dt j = Fdt.word src j := by
  have eq (k : Nat) (hk : k < 4) := a.byte (j+k) (Mask.sub out hk)
  simp only [Fdt.word,Fdt.be,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem cell {node : Fdt.Node} {key : String} (ok : mask.fixed node key = true) :
    Fdt.cell dt node key = Fdt.cell src node key := by
  unfold Mask.fixed at ok
  rw [Fdt.cell,Fdt.cell]
  cases eq : node.get key with
  | none => rfl
  | some p =>
    by_cases len : p.len = 4
    · simp only [eq,len] at ok
      simp only [bind,Option.bind,a.word p.off (of_decide_eq_true ok)]
    simp [len,guard]
    rfl

theorem names {e : Nat} (before : mask.before e) (i n : Nat) :
    Fdt.cstr dt (e + i) n = Fdt.cstr src (e + i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have out : mask.outside (e + i) 1 := by
      exact ⟨.inr (Nat.le_trans before.1 (Nat.le_add_right _ _)),
        fun p hp => .inr (Nat.le_trans (before.2 p hp) (Nat.le_add_right _ _))⟩
    rw [Fdt.cstr,Fdt.cstr,a.byte _ out,Nat.add_assoc,ih]

theorem header_eq : Fdt.header dt = Fdt.header src := by
  simp only [Fdt.header,a.size,a.hdr 0 (by decide),a.hdr 4 (by decide),a.hdr 8 (by decide),
    a.hdr 12 (by decide),a.hdr 20 (by decide),a.hdr 24 (by decide),a.hdr 32 (by decide),
    a.hdr 36 (by decide)]

theorem string_ok {pos n : Nat} {name : Fdt.Name} (ok : Fdt.cstr src pos n = some name)
    (out : mask.outside pos (name.length+1)) : Fdt.cstr dt pos n = some name := by
  induction n generalizing pos name with
  | zero => cases ok
  | succ n ih =>
    rw [Fdt.cstr] at ok ⊢
    rw [a.byte pos (Mask.part out (by omega) (by omega))]
    dsimp only at ok ⊢
    split at ok
    · rename_i eq
      rw [ite_eq_left eq]; exact ok
    · rename_i ne
      rw [ite_eq_right ne]
      obtain ⟨tail,read,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [ih read (Mask.part out (by omega) (by simp only [List.length_cons]; omega))]
      rfl

theorem walk_eq (h : Fdt.Header) (strings : mask.before h.strings) (fuel pos : Nat)
    (ok : clear mask src h.stop pos fuel = true) (stack : List Fdt.Node) (t : Fdt.PartialTree) :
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
      have size := a.word (pos+4) (Mask.part rest.1 (by omega) (by omega))
      have off := a.word (pos+8) (Mask.part rest.1 (by omega) (by omega))
      have names := a.names strings
      simp only [size,off,names,ih _ rest.2]
    | 0 | 5 | 6 | 7 | 8 | 9 | _+10 => rfl

theorem parse (ok : parserClear mask src = true) : Fdt.parse dt = Fdt.parse src := by
  rw [parserClear,Bool.and_eq_true] at ok
  replace ok := ok.2
  split at ok
  · contradiction
  rename_i h header
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [Fdt.parse,Fdt.parse,a.header_eq,header]
  exact a.walk_eq h ok.1 _ _ ok.2 [] {}

theorem widths {tree : Fdt.Tree} (ok : parserClear mask src = true)
    (parsed : Fdt.parse src = some tree) : Fdt.widths dt tree.root = Fdt.widths src tree.root := by
  rw [parserClear,Bool.and_eq_true,parsed,Option.all_some,Bool.and_eq_true] at ok
  rw [Fdt.widths,Fdt.widths,a.cell ok.1.1,a.cell ok.1.2]

theorem offset (ok : parserClear mask src = true) :
    bankSignature dt = bankSignature src := by
  simp only [bankSignature,Geometry.DecodeRoute.offset,Fdt.memoryWidths,a.parse ok]
  cases parsed : Fdt.parse src with
  | none => rfl
  | some t => simp only [Option.bind_some,a.widths ok parsed]

end Agreement

namespace Layout
variable {src dt : File} (a : Layout src dt)
include a

theorem parse (ok : parserLayout src = true) : Fdt.parse dt = Fdt.parse src :=
  (a.agreement []).parse ok

theorem offset (ok : parserLayout src = true) :
    bankSignature dt = bankSignature src :=
  (a.agreement []).offset ok

end Layout
end M0.Runtime.Reloc.Family
