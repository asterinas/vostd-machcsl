import M0.Runtime.Kspace.Table.Cursor.Select

/-! Both cursor argument paths write the same slots and preserve
the caller's saved registers outside the documented clobber set. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (core move literal branch)
variable {s t u : State} {root limit : PAddr} {d : Nat} {x : BitVec 32}

def result (t : State) (limit : PAddr) (d : Nat) :=
  withArgs (configured (inspected t limit d) limit) d

theorem tuned (s : State) (limit : PAddr) :
    (configured s limit).mem = s.mem ∧ (configured s limit).regs.get 15 = level limit ∧
      ∀ i : BitVec 5, i ≠ 11 → i ≠ 15 → (configured s limit).regs.get i = s.regs.get i := by
  unfold configured
  split
  · refine ⟨rfl,rfl,?_⟩
    intro i _ he
    simp only [State.set,RegMap.get,RegMap.set,ite_eq_right he]
  refine ⟨rfl,rfl,?_⟩
  intro i ne he
  simp only [State.set,RegMap.get,RegMap.set,ite_eq_right ne,ite_eq_right he]

theorem suffix (h : Saved s t root limit x d) (range : Range limit) (room : Room d) :
    Route (inspect ++ alternatives ++ setup) resumePC t exitPC (result t limit d) := by
  have test := select (s := inspected t limit d) range rfl rfl
  have stack := (tuned (inspected t limit d) limit).2.2 2 (by decide) (by decide)
  have endRun := argsRun (stack.trans h.stack)
  exact ((Route.exactRun (inspectRun h range room)).append test).append (.exactRun endRun)

theorem post (h : Saved s t root limit x d) (range : Range limit) (room : Room d) :
    Post s (result t limit d) root limit x d := by
  obtain ⟨mem,order,keeps⟩ := tuned (inspected t limit d) limit
  have memory : (result t limit d).mem = (inspected t limit d).mem := mem
  obtain ⟨first,last,writes⟩ := inspectedWords (t := t) room h.space limit
  refine ⟨⟨(keeps 2 (by decide) (by decide)).trans h.stack,rfl,rfl,rfl,rfl,rfl,order,rfl,
      ?_,?_,?_,range⟩,
    (keeps 8 (by decide) (by decide)).trans h.frame,
    keeps 19 (by decide) (by decide),keeps 21 (by decide) (by decide),?_,?_,?_,?_⟩
  · rw [memory]
    exact writes.keep h.rootWord (.inr room.geometry.1)
  · rw [memory]; exact first
  · rw [memory]; exact last
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨a,b,c,e,f,g,i,j,l,o⟩ := hk
    have original := h.keeps k (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨a,b,c,e,f⟩)
    have middle := keeps k e j
    simp only [result,withArgs,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right c,
      ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right i]
    change (configured (inspected t limit d) limit).regs.get k = s.regs.get k
    rw [middle]
    simp only [inspected,loaded,added,RegMap.get,RegMap.set,ite_eq_right c,
      ite_eq_right e,ite_eq_right f,ite_eq_right l,ite_eq_right o]
    exact original
  · rw [memory]
    exact fun ok => writes.has (h.space ok)
  · rw [memory]
    exact writes.keep h.counter (.inl (Nat.le_trans room.geometry.2.2 (by decide +kernel)))
  rw [memory]
  exact ⟨_,_,written s root d,h.writes,writes⟩

end M0.Runtime.Kspace.Table.Cursor
