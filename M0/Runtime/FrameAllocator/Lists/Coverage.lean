import M0.Runtime.FrameAllocator.Lists.Model
import M0.Runtime.FrameAllocator.Chunk.Arithmetic

/-! A pure description of the greedy split and its effect on the
free lists. The recursion guard follows from the proved decrease
for every call reached by the allocator. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL
open Buddy (order chunkBytes)
open Chunk (following rest progress)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

structure Block where
  addr : PAddr
  order : Nat
  deriving DecidableEq, Repr

def Block.stop (x : Block) := x.addr.toNat + chunkBytes x.order

def Block.contains (x : Block) (a : Nat) := x.addr.toNat ≤ a ∧ a < x.stop

/-- A contiguous sequence of aligned blocks between two byte offsets. -/
def Covers : List Block → Nat → Nat → Prop
  | [], first, last => first = last
  | x::xs, first, last => x.addr.toNat = first ∧ x.order < 32 ∧
      x.addr.toNat % chunkBytes x.order = 0 ∧ Covers xs x.stop last

def blocks (lo bytes : PAddr) : List Block :=
  if _less : (rest lo bytes).toNat < bytes.toNat then
    ⟨lo,order lo bytes⟩ :: blocks (following lo bytes) (rest lo bytes)
  else []
termination_by bytes.toNat

def starts (k : Nat) : List Block → List PAddr
  | [] => []
  | x::xs => if x.order = k then x.addr :: starts k xs else starts k xs

def Model.submit (model : Model) (xs : List Block) : Model :=
  xs.foldl (fun m x => m.add x.addr x.order) model

def Model.feed (model : Model) (lo bytes : PAddr) : Model := model.submit (blocks lo bytes)

variable {lo bytes : PAddr} {k : Nat} {x : Block} {xs : List Block} {m : Model}

theorem blocks_zero (lo : PAddr) : blocks lo 0 = [] := by
  rw [blocks,dite_eq_right (show ¬ (rest lo 0).toNat < (0 : PAddr).toNat from Nat.not_lt_zero _)]

theorem blocks_cons (range : Buddy.Range lo bytes) :
    blocks lo bytes = ⟨lo,order lo bytes⟩ :: blocks (following lo bytes) (rest lo bytes) := by
  rw [blocks,dite_eq_left (progress range).decrease]

theorem Model.feed_step (m : Model) (range : Buddy.Range lo bytes) :
    m.feed lo bytes = (m.add lo (order lo bytes)).feed (following lo bytes) (rest lo bytes) := by
  rw [feed,blocks_cons range]
  rfl

theorem Model.feed_zero (m : Model) (lo : PAddr) : m.feed lo 0 = m := by
  rw [feed,blocks_zero]; rfl

theorem Model.submit_append (m : Model) (xs ys : List Block) :
    m.submit (xs ++ ys) = (m.submit xs).submit ys := by
  simp only [submit,List.foldl_append]

theorem Model.heads_eq (m : Model) (xs : List Block) (k : Nat) :
    (m.submit xs).heads k = (starts k xs).reverse ++ m.heads k := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change ((m.add x.addr x.order).submit xs).heads k = _
    rw [ih,starts]
    by_cases same : x.order = k
    · subst k; simp [Model.add]
    simp [Model.add,same]

theorem Model.mem_iff (m : Model) (xs : List Block) (a : PAddr) (k : Nat) :
    a ∈ (m.submit xs).heads k ↔ ⟨a,k⟩ ∈ xs ∨ a ∈ m.heads k := by
  rw [heads_eq,List.mem_append,List.mem_reverse]
  have eq : a ∈ starts k xs ↔ (⟨a,k⟩ : Block) ∈ xs := by
    induction xs with
    | nil => simp [starts]
    | cons x xs ih =>
      cases x with
      | mk v j =>
        by_cases same : j = k
        · subst j; simp [starts,ih]
        simp [starts,same,Ne.symm same,ih]
  rw [eq]

theorem Model.label (m : Model) (xs : List Block) (occupied : m.heads k ≠ []) :
    (m.submit xs).tag k = m.tag k := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change ((m.add x.addr x.order).submit xs).tag k = _
    by_cases same : x.order = k
    · subst k
      rw [ih (m.add x.addr x.order) (by simp [Model.add])]
      simp [Model.add,occupied]
    rw [ih (m.add x.addr x.order) (by simp [Model.add,same,occupied])]
    simp [Model.add,same]

theorem Model.issued (h : m.Issued) (legal : ∀ x ∈ xs, x.order < 32) :
    (m.submit xs).Issued := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    exact ih (h.add x.addr (legal x List.mem_cons_self))
      (fun y hy => legal y (List.mem_cons_of_mem x hy))

end M0.Runtime.FrameAllocator.Lists
