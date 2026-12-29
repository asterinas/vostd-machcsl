import M0.Runtime.FrameAllocator.Lists.Model

/-! The memory representation includes the list links in each frame
descriptor. A non-member carries no list tag, even when the frame
is reserved for other uses. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def front : List PAddr → PAddr
  | [] => 0
  | a :: _ => Unused.cursor a

def back : List PAddr → PAddr
  | [] => 0
  | [a] => Unused.cursor a
  | _ :: b :: xs => back (b :: xs)

structure Node (b : BootConfig) (m : Memory) (k : Nat) (id a prev target : PAddr) : Prop where
  frame : Slot.Frame b a
  aligned : a.toNat % Buddy.chunkBytes k = 0
  first : Word m (Slot.pa b a 0) 8 target
  second : Word m (Slot.pa b a 1) 8 prev
  order : Word m (Slot.pa b a 2) 8 (BitVec.ofNat 64 k)
  ref : Word m (Slot.pa b a 5) 8 (-2)
  vtable : Word m (Slot.pa b a 6) 8 Enlist.table
  tag : Word m (Slot.pa b a 7) 8 id

def Chain (b : BootConfig) (m : Memory) (k : Nat) (id : PAddr) : PAddr → List PAddr → Prop
  | _, [] => True
  | prev, a :: xs => Node b m k id a prev (front xs) ∧ Chain b m k id (Unused.cursor a) xs

structure Bucket (b : BootConfig) (m : Memory) (k : Nat) (id : PAddr) (xs : List PAddr) : Prop where
  head : Word m (field k 0) 8 (front xs)
  tail : Word m (field k 8) 8 (back xs)
  length : Word m (field k 16) 8 (BitVec.ofNat 64 xs.length)
  label : Word m (field k 24) 8 id
  nodup : xs.Nodup
  chain : Chain b m k id 0 xs

structure Stored (b : BootConfig) (m : Memory) (model : Model) : Prop where
  issued : model.Issued
  source : Word m ListId.counter 8 model.source
  amount : Word m totalPA 8 model.amount
  bucket : ∀ k, k < 32 → Bucket b m k (model.tag k) (model.heads k)
  outside : ∀ {a}, Slot.Frame b a → (∀ k, k < 32 → a ∉ model.heads k) →
    Word m (Slot.pa b a 7) 8 0

variable {b : BootConfig} {m : Memory} {model : Model} {k : Nat}
    {prev id a : PAddr} {xs : List PAddr}

theorem Chain.get (h : Chain b m k id prev xs) (hit : a ∈ xs) :
    ∃ l r, Node b m k id a l r := by
  induction xs generalizing prev with
  | nil => cases hit
  | cons v ys ih =>
    rcases List.mem_cons.mp hit with eq | mem
    · subst a; exact ⟨_,_,h.1⟩
    exact ih h.2 mem

namespace Stored
variable (h : Stored b m model)
include h

theorem frame (small : k < 32) (hit : a ∈ model.heads k) : Slot.Frame b a := by
  obtain ⟨_,_,node⟩ := (h.bucket k small).chain.get hit
  exact node.frame

theorem aligned (small : k < 32) (hit : a ∈ model.heads k) :
    a.toNat % Buddy.chunkBytes k = 0 := by
  obtain ⟨_,_,node⟩ := (h.bucket k small).chain.get hit
  exact node.aligned

theorem descriptor (small : k < 32) (hit : a ∈ model.heads k) :
    Word m (Slot.pa b a 7) 8 (model.tag k) := by
  obtain ⟨_,_,node⟩ := (h.bucket k small).chain.get hit
  exact node.tag

theorem tag (small : k < 32) (hit : a ∈ model.heads k) : model.tag k ≠ 0 := by
  intro eq
  rw [(h.issued.vacant k small).mpr eq] at hit
  cases hit

theorem disjoint {j : Nat} (left : j < 32) (right : k < 32)
    (first : a ∈ model.heads j) (second : a ∈ model.heads k) : j = k := by
  have eq := (h.descriptor left first).symm.trans (h.descriptor right second)
  exact h.issued.unique j k left right (congrArg Prod.fst (Option.some.inj eq)) (h.tag right second)

theorem free (cell : Slot.Cell b m a) (k : Nat) (small : k < 32) : a ∉ model.heads k := by
  intro hit
  have eq := (h.descriptor small hit).symm.trans (cell.side 7 (by decide) (by decide) (by decide))
  exact h.tag small hit (congrArg Prod.fst (Option.some.inj eq))

theorem vacant (small : k < 32) (empty : model.heads k = []) :
    Buddy.Vacant m k 0 model.amount := by
  have list := h.bucket k small
  rw [empty,(h.issued.vacant k small).mp empty] at list
  exact ⟨list.head,list.tail,list.length,list.label,h.amount⟩

theorem occupied (small : k < 32) (nonempty : model.heads k = prev :: xs) :
    PushFront.More.Occupied b m k prev (model.tag k) (BitVec.ofNat 64 (xs.length+1))
      model.amount (back (prev::xs)) := by
  have list := h.bucket k small
  rw [nonempty] at list
  exact ⟨list.head,list.tail,list.length,list.label,h.amount,list.chain.1.second⟩

end Stored
end M0.Runtime.FrameAllocator.Lists
