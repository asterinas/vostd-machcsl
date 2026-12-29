import M0.Runtime.Metadata.Scan.Follows
import M0.Runtime.Metadata.Scan.Model

/-! The scan order consists of at most four nonempty intervals.
The first selection and every re-entry follow the same filtered list.
Induction on its remaining suffix covers the empty pools too. -/
namespace M0.Runtime.Metadata.Scan.Model

def byPool (m : Model) (k : Pool) : List Item :=
  [⟨k,.left⟩,⟨k,.right⟩].filter fun i => (m.piece i).nonempty

def pieces (m : Model) : List Item := m.byPool .low ++ m.byPool .high

variable (m : Model) {i : Item} {xs : List Item}

theorem mem_byPool (k : Pool) :
    i ∈ m.byPool k ↔ i.pool = k ∧ (m.piece i).nonempty = true := by
  rw [byPool,List.mem_filter]
  obtain ⟨_,s⟩ := i
  cases s <;> simp

theorem mem_pieces : i ∈ m.pieces ↔ (m.piece i).nonempty = true := by
  rw [pieces,List.mem_append,mem_byPool,mem_byPool]
  cases i.pool <;> simp

theorem length_bound : m.pieces.length ≤ 4 := by
  rw [pieces,List.length_append]
  have length (k : Pool) : (m.byPool k).length ≤ 2 :=
    List.length_filter_le (fun i : Item => (m.piece i).nonempty) [⟨k,.left⟩,⟨k,.right⟩]
  exact Nat.add_le_add (length .low) (length .high)

theorem select_eq (k : Pool) : m.select k = (m.byPool k).head? := by
  cases h : (m.left k).nonempty <;> cases r : (m.right k).nonempty <;>
    simp [byPool,select,piece,h,r]

theorem first_eq : m.first = m.pieces.head? := by
  rw [pieces,List.head?_append,first,select_eq,select_eq]

private theorem prependPool (k : Pool) (last : m.afterPool k = xs.head?)
    (cont : Follows m.successor xs) : Follows m.successor (m.byPool k ++ xs) := by
  apply Follows.pair _ _ _ _ _ cont
  · cases r : (m.right k).nonempty <;> simp [successor,last,piece,r]
  simp [successor,last]

theorem successor_eq (suffix : (i :: xs) <:+ m.pieces) : m.successor i = xs.head? := by
  have finish := Follows.nil m.successor
  have high := m.prependPool .high rfl finish
  rw [List.append_nil] at high
  exact m.prependPool .low (m.select_eq .high) high suffix

end M0.Runtime.Metadata.Scan.Model
