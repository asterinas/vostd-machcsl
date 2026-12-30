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

variable {source rank lo hi : PAddr}

theorem resultMem : (result s root d source rank lo hi).mem =
    install (pushed s d).mem (scratch d source hi) := by
  simp only [result,recorded,cached,prepared,opened,accepted,checked,bounded,testing,spilled,
    State.set,scratch,head,tail,List.cons_append,List.nil_append,install]

theorem other (i : BitVec 5) (skip : i ∉ [2,8,9,10,11,12,13,14,15,19,20,21,23,24,25,26]) :
    (result s root d source rank lo hi).regs.get i = s.regs.get i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
  obtain ⟨a,b,c,e,f,g,j,k,l,m,n,p,q,r,u,v⟩ := skip
  simp only [result,recorded,cached,prepared,opened,accepted,checked,bounded,testing,spilled,pushed,
    Callee.Frame.pushed,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right j,ite_eq_right k,ite_eq_right l,
    ite_eq_right m,ite_eq_right n,ite_eq_right p,ite_eq_right q,ite_eq_right r,
    ite_eq_right u,ite_eq_right v]

/-- State at the first table lookup, before reading any root bytes. -/
structure LookupState (s t : State) (root : PAddr) (d : Nat) (source rank lo hi : PAddr) : Prop where
  top : t.regs.get 20 = 4
  order : t.regs.get 21 = rank
  start : t.regs.get 19 = lo
  last : t.regs.get 24 = hi + (-1)
  base : t.regs.get 26 = direct 0
  mask : t.regs.get 23 = Setup.ppnMask
  table : t.regs.get 9 = root
  empty : t.regs.get 10 = 0
  bias : t.regs.get 25 = Setup.metaBase
  stack : t.regs.get 2 = sp d
  keeps : ∀ i : BitVec 5, i ∉ [2,8,9,10,11,12,13,14,15,19,20,21,23,24,25,26] →
    t.regs.get i = s.regs.get i
  saved : Callee.Frame.Saved sizeBytes (sp d) s.regs t.mem
  image : t.mem = install (pushed s d).mem (scratch d source hi)
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (fromPA d) 240

theorem lookup (h : Request s root d source rank lo hi) :
    LookupState s (result s root d source rank lo hi) root d source rank lo hi := by
  have saves : Callee.Frame.Saved sizeBytes (sp d) s.regs (pushed s d).mem :=
    Callee.Frame.saved h.space h.layout.frame
  have edits := h.layout.edits s source hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,other,?saved,resultMem,?space,?writes⟩
  case saved => rw [resultMem]; exact h.layout.preserve source hi saves
  case space => rw [resultMem]; exact fun ok => edits.has (h.space ok)
  case writes => rw [resultMem]; exact edits
  all_goals
    simp +decide only [result,recorded,cached,prepared,opened,accepted,checked,bounded,testing,
      spilled,pushed,Callee.Frame.pushed,State.set,RegMap.get,RegMap.set,ite_true,ite_false]

theorem post (h : Ready s root limit d) :
    Post s (result s root d Cursor.location (level limit) (direct 0) (direct limit)) root limit d := by
  have out := lookup h.request
  have space : Walk.StackSpace (pushed s d).mem := fun ok => (pushEdits h.checkArgs).has (h.space ok)
  exact ⟨⟨h.range,out.top,out.order,out.start,out.last,out.base,out.mask,out.table,out.empty⟩,
    out.bias,out.stack,out.keeps,out.saved,by rw [out.image]; exact h.layout.locals limit space,
    out.space,out.writes⟩

end M0.Runtime.Kspace.Table.Cursor.New
