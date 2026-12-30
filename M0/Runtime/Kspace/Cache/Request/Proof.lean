import M0.Runtime.Kspace.Cache.Request.Layout
import M0.Runtime.Kspace.Cache.Request.Stock

/-! Link the normal allocator prologue to the same hit and debit
used inside the standalone cache contract. Exact writes below SP
are kept separate from the fields of the per-CPU cache. -/
namespace M0.Runtime.Kspace.Cache.Request
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer (Slots)
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u v : State} {a : PAddr}
variable {d : Nat} {old : PAddr} {xs : List PAddr} {m n : Memory} {q : RegMap}

theorem spills (h : Ready s d xs old) (jump : Next.Request.Post s u) :
    Writes s.mem u.mem (first d) 40 := by
  rw [jump.mem]
  exact h.room.footprint h.stack

theorem caller (h : Ready s d xs old) (jump : Next.Request.Post s u)
    (data : Stock u.mem xs old) : Hit.Caller s.regs u old := by
  refine ⟨?_,jump.size,(jump.keeps 3 (by decide)).trans h.gp,jump.sie,
    ?_,?_,?_,data.cpu,data.count⟩
  · rw [jump.address,Next.cache,h.gp,CpuLocal.primary]
  all_goals rw [jump.sp]
  · rw [Next.Request.frame,BitVec.add_assoc,show (-48 : PAddr) + 48 = 0 by decide]
    exact BitVec.add_zero _
  · rw [jump.mem]
    exact h.room.saved h.stack h.space
  exact h.room.disjoint h.stack

theorem post {i : Fin 12} (h : Ready s d (xs ++ [a]) old) (jump : Next.Request.Post s u)
    (result : Hit.Post s.regs u t i a old) (left : Hit.Contents t.mem xs) :
    Post s t d xs a old := by
  have writes := spills h jump
  have data := h.stock.keep writes (Separate.below h.room.below)
  refine ⟨result.tag,result.payload,?_,data.pop result left,writes.toShape.trans result.shape,
    fun word away => result.keep (writes.keep word away.1) away.2⟩
  intro k hk
  have cases : k ∈ [1,2,8,9,18,19] ∨ k = 3 ∨
      k ∈ [20,21,22,23,24,25,26,27] ∧ k ∉ [2,8,9,10,12,18] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases cases with saved | rfl | ⟨other,kept⟩
  · exact result.restored k saved
  · exact result.gp.trans (jump.keeps 3 (by decide))
  exact (result.other k other).trans (jump.keeps k kept)

end M0.Runtime.Kspace.Cache.Request
