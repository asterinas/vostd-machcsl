import M0.Runtime.Kspace.Table.Boot.Linear.Boundary
import M0.Runtime.Kspace.Table.DirectMap.Down.Link

/-! The cursor after a nonempty remainder selects exactly the first slot
past the completed GiB prefix. Locating the slot leaves the caller frame
and all metadata unchanged. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem Reached.down (h : Reached img b s t r a x word)
    (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    Down.Ready t (a+4096) cursorDepth b.limit (direct (offset (count b))) (count b) := by
  obtain ⟨_,_,post⟩ := h.trace
  rw [ite_eq_right rest] at post
  refine ⟨post.cursor,post.current,?_,post.bias,post.object,h.live.held.frame.aligned,
    index base small (Nat.le_refl _),count_lt small⟩
  rw [post.tag,Cursor.level,small]
  unfold tailPage
  split <;> decide +kernel

theorem Reached.afterDown (h : Reached img b s t r a x word)
    (rest : b.limit.toNat % 2^30 ≠ 0)
    (post : Down.Post t u (a+4096) cursorDepth b.limit (count b)) :
    u.regs.get 2 = DirectMap.Enter.sp cursorDepth ∧ Walk.StackSpace u.mem ∧
    u.regs.get 21 = (tailPage b).tag ∧ u.regs.get 8 = Stack.addr cursorDepth + 48 ∧
    Live s.mem b u.mem a word (count b) := by
  obtain ⟨_,_,enter⟩ := h.trace
  rw [ite_eq_right rest] at enter
  rw [post.mem]
  exact ⟨(post.keeps 2 (by decide)).trans enter.stack,enter.space,
    (post.keeps 21 (by decide)).trans enter.tag,
    (post.keeps 8 (by decide)).trans enter.cursor,h.live⟩

end M0.Runtime.Kspace.Table.Boot.Linear
