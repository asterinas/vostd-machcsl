import M0.DeviceTree.Format.Lexical

/-! DTSpec v0.4 §2.2. The 31-character limit applies to the node-name
component. Interpret the unit address only with the appropriate bus
binding, outside this lexical test. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

def letter (c : Nat) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

def componentChar (c : Nat) : Bool :=
  letter c || (48 ≤ c && c ≤ 57) || [44,46,95,43,45].contains c

def propertyChar (c : Nat) : Bool :=
  componentChar c || c == 63 || c == 35

def propertyName (key : Name) : Bool :=
  !key.isEmpty && key.length ≤ 31 && key.all propertyChar

def unit (xs : Name) : Bool :=
  match xs with
  | [] => true
  | 64::rest => !rest.isEmpty && rest.all componentChar
  | _ => false

/-- Only non-root nodes take this path. The empty root name is handled
by the root grammar. The first @ separates the two components. -/
def nodeName (name : Name) : Bool :=
  let stem := name.takeWhile (· != 64)
  stem.head?.any letter && stem.length ≤ 31 && stem.all componentChar &&
    unit (name.drop stem.length)

private theorem component_ascii (c : Nat) (ok : componentChar c = true) : c < 128 := by
  simp [componentChar,letter] at ok
  omega

theorem property_ascii {key : Name} (ok : propertyName key = true) :
    ∀ c ∈ key, c < 128 := by
  intro c mem
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c mem
  simp only [propertyChar,Bool.or_eq_true,beq_iff_eq] at valid
  rcases valid with (h|rfl)|rfl
  · exact component_ascii _ h
  all_goals decide

private theorem unit_ascii {xs : Name} (ok : unit xs = true) :
    ∀ c ∈ xs, c < 128 := by
  intro c mem
  match xs with
  | [] => contradiction
  | x::rest =>
    by_cases eq : x = 64
    · subst x
      rcases List.mem_cons.mp mem with rfl|later
      · decide
      exact component_ascii _ (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c later)
    simp [unit,eq] at ok

theorem node_ascii {name : Name} (ok : nodeName name = true) :
    ∀ c ∈ name, c < 128 := by
  let stem := name.takeWhile (· != 64)
  have bytes : stem.all componentChar = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have suffix : unit (name.drop stem.length) = true := (Bool.and_eq_true_iff.mp ok).2
  have split : stem ++ name.drop stem.length = name := by
    have h : List.IsPrefix stem name := List.takeWhile_prefix (· != 64)
    obtain ⟨suffix,eq⟩ := h
    rw [←eq,List.drop_left]
  intro c mem
  have inside : c ∈ stem ++ name.drop stem.length := by rw [split];exact mem
  rcases List.mem_append.mp inside with a|b
  · exact component_ascii _ (List.all_eq_true.mp bytes c a)
  exact unit_ascii suffix c b

end M0.Runtime.Fdt.Format
