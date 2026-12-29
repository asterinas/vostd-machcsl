import M0.Runtime.FrameAllocator.Lists.Stored
import M0.Runtime.FrameAllocator.Lists.Partition

/-! For a block inserted between two subsequences, the next link
points to the head before insertion. The predecessor is the first
later insertion at the same order. The ID is chosen once, when the
order receives its first block. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m : Memory} {model : Model} {k : Nat}
    {prev id a : PAddr} {xs ys : List PAddr} {left right : List Block} {x : Block}

theorem Chain.split (h : Chain b m k id prev (xs ++ a::ys)) :
    Node b m k id a (if xs = [] then prev else back xs) (front ys) := by
  induction xs generalizing prev with
  | nil =>
    rw [List.nil_append,Chain] at h
    rw [ite_eq_left rfl]
    exact h.1
  | cons v xs ih =>
    rw [List.cons_append,Chain] at h
    have rest := ih h.2
    cases xs <;> simp only [List.cons_ne_nil,ite_false,ite_true,back] at rest ⊢ <;> exact rest

theorem Stored.position (h : Stored b m model) (small : k < 32)
    (eq : model.heads k = xs ++ a::ys) : Node b m k (model.tag k) a (back xs) (front ys) := by
  have chain := (h.bucket k small).chain
  rw [eq] at chain
  have atSlot := chain.split
  cases xs <;> simp only [List.cons_ne_nil,ite_false,ite_true,back] at atSlot ⊢ <;> exact atSlot

theorem Model.inserted (model : Model) (x : Block) (left right : List Block) :
    (model.submit (left ++ x::right)).heads x.order =
    (starts x.order right).reverse ++ x.addr :: (model.submit left).heads x.order := by
  rw [submit_append]
  change (((model.submit left).add x.addr x.order).submit right).heads x.order = _
  rw [heads_eq]
  simp only [Model.add,ite_true]

def Model.pending (model : Model) (k : Nat) :=
  if model.heads k = [] then model.source else model.tag k

theorem Model.insertedId (model : Model) (x : Block) (left right : List Block) :
    (model.submit (left ++ x::right)).tag x.order = (model.submit left).pending x.order := by
  rw [submit_append]
  change (((model.submit left).add x.addr x.order).submit right).tag x.order = _
  rw [Model.label _ _ (by simp [Model.add])]
  simp only [Model.pending,Model.add,true_and]

theorem Stored.placed (h : Stored b m (model.submit (left ++ x::right))) (small : x.order < 32) :
    Node b m x.order ((model.submit left).pending x.order) x.addr
      (back (starts x.order right).reverse) (front ((model.submit left).heads x.order)) := by
  have node := h.position small (model.inserted x left right)
  rw [model.insertedId x left right] at node
  exact node

theorem Stored.inBlock {lo bytes : PAddr} (h : Stored b m (model.feed lo bytes))
    (range : Buddy.Range lo bytes) (eq : blocks lo bytes = left ++ x::right) :
    Node b m x.order ((model.submit left).pending x.order) x.addr
      (back (starts x.order right).reverse) (front ((model.submit left).heads x.order)) := by
  have hit : x ∈ blocks lo bytes := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
  rw [Model.feed,eq] at h
  exact h.placed ((covers range).member hit).2.2.1

end M0.Runtime.FrameAllocator.Lists
