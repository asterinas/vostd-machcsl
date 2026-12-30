import M0.Runtime.Kspace.Table.Cursor.New.Finish

/-! The metadata cursor becomes a physical root by removing the
descriptor bias. The saved arguments and all caller spills remain
accessible at the first page-table lookup. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)
open PadIntegral (core move literal branch)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

theorem resultMem : (result s root limit d).mem =
    install (pushed s d).mem (scratch d limit) := by
  simp only [result,recorded,cached,prepared,opened,accepted,checked,bounded,tested,spilled,
    State.set,scratch,head,tail,List.cons_append,List.nil_append,install]

theorem other (i : BitVec 5) (hi : i ∉ [2,8,9,10,11,12,13,14,15,19,20,21,23,24,25,26]) :
    (result s root limit d).regs.get i = s.regs.get i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨a,b,c,e,f,g,j,k,l,m,n,p,q,r,u,v⟩ := hi
  simp only [result,recorded,cached,prepared,opened,accepted,checked,bounded,tested,spilled,pushed,
    Callee.Frame.pushed,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right j,ite_eq_right k,ite_eq_right l,
    ite_eq_right m,ite_eq_right n,ite_eq_right p,ite_eq_right q,ite_eq_right r,
    ite_eq_right u,ite_eq_right v]

theorem post (h : Ready s root limit d) : Post s (result s root limit d) root limit d := by
  have saves : Callee.Frame.Saved sizeBytes (sp d) s.regs (pushed s d).mem :=
    Callee.Frame.saved h.space h.layout.frame
  have space : Walk.StackSpace (pushed s d).mem := fun ok => (pushEdits h).has (h.space ok)
  have edits := h.layout.edits s limit
  refine ⟨⟨h.range,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,other,?saved,?locals,?space,?writes⟩
  case saved => rw [resultMem]; exact h.layout.preserve limit saves
  case locals => rw [resultMem]; exact h.layout.locals limit space
  case space => rw [resultMem]; exact fun ok => edits.has (h.space ok)
  case writes => rw [resultMem]; exact edits
  all_goals
    simp +decide only [result,recorded,cached,prepared,opened,accepted,checked,bounded,tested,
      spilled,pushed,Callee.Frame.pushed,State.set,RegMap.get,RegMap.set,ite_true,ite_false]

end M0.Runtime.Kspace.Table.Cursor.New
