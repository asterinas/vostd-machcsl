import M0.Runtime.Kspace.Pool.Split.Geometry
import M0.Runtime.Kspace.Pool.Stock.Remove
import M0.Runtime.FrameAllocator.Lists.Copy

/-! No extra configuration assumption is needed for the descriptor
claimed by a split. Every interior page of an initially listed block
is unclaimed and cannot itself be the head of another listed block. -/
namespace M0.Runtime.Kspace.Pool.Split
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Buddy (chunkBytes)

structure Interior (b : BootConfig) (m : Memory) (a : PAddr) (k : Nat) : Prop extends Block b a k where
  free : ∀ {u}, Slot.Frame b u → a.toNat < u.toNat →
    u.toNat < a.toNat + chunkBytes k → Slot.Cell b m u

namespace Interior
variable {b : BootConfig} {m n : Memory} {a : PAddr} {i k : Nat}

variable (h : Interior b m a k)
include h

theorem rightCell (small : k < 32) (lt : i < k) : Slot.Cell b m (right a i) := by
  apply h.free (h.half small lt).frame
  · rw [h.right_nat small lt]; exact Nat.lt_add_of_pos_right (pos i)
  rw [h.right_nat small lt]; exact Nat.add_lt_add_left (grow lt) _

omit h in
theorem afterRemove {s t : State} {xs : List PAddr} {req : Nat} {model : Lists.Model}
    (h : Interior b s.mem a k) (stored : Stock.Buckets b s.mem model)
    (p : Plan b) (head : model.heads k = a :: xs)
    (ready : Remove.Ready b s req k a xs (model.tag k))
    (post : Remove.Post b s t req k a xs (model.tag k)) :
    Interior b t.mem a k := by
  refine ⟨h.toBlock,?_⟩
  intro u frame lt top
  have cell := h.free frame lt top
  have diff : a ≠ u := fun eq => Nat.ne_of_lt lt (congrArg BitVec.toNat eq)
  have away : u ∉ xs := fun hit => stored.free cell k ready.small
    (head.symm ▸ List.mem_cons_of_mem _ hit)
  exact Lists.Copy.cell (post.unaffected p ready frame diff away) cell

end Interior
end M0.Runtime.Kspace.Pool.Split
