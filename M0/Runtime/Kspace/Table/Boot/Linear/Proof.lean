import M0.Runtime.Kspace.Table.Boot.Linear.Spec
import M0.Runtime.Kspace.Table.Boot.Install.Preserve
import M0.Runtime.Kspace.Table.Boot.Install.Iterator
import M0.Runtime.Kspace.Table.Boot.CursorStep

/-! Preserve the child, its lock and both descriptor counts when the
selector sends a new argument. Each successful 1 GiB mapping restores
the advanced iterator and the cursor for the next index. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

variable {src pre z : State}

theorem Live.sent (h : Live b s.mem a word i) (p : Plan b)
    (sent : Loop.Sent s src cursorDepth (offset i) (left b i)) : Live b src.mem a word i := by
  obtain ⟨_,_,same,out⟩ := sent
  rw [←same] at h
  obtain ⟨held,parent,child⟩ := out.metadata cursorRoom p h.root h.held h.parent h.child
  exact ⟨h.root,h.region,h.cursor.afterInvoke cursorRoom out,held,parent,child,out.isa cursorRoom h.isa⟩

theorem Live.enter (h : Live b src.mem a word i) (base : Cursor.Range b.limit)
    (small : Cursor.wide b.limit = false) (hi : i < count b)
    (sent : Loop.Sent s src cursorDepth (offset i) (left b i)) :
    DirectMap.Enter.Ready src (a+4096) cursorDepth b.limit (offset i) := by
  have same := selected base small hi
  have level : Loop.selected (offset i) (left b i) = .large (DirectMap.first b.limit) := by
    rw [same,DirectMap.first,small]
    rfl
  obtain ⟨_,_,_,out⟩ := sent
  rw [level] at out
  exact DirectMap.Enter.fromRequest cursorRoom (range base (Nat.le_of_lt hi))
    (by decide +kernel) (more hi) level out h.cursor.object

theorem Live.install (h : Live b src.mem a word i) (p : Plan b) (base : Cursor.Range b.limit)
    (small : Cursor.wide b.limit = false) (hi : i < count b)
    (enter : DirectMap.Enter.Post src u (a+4096) cursorDepth b.limit (offset i))
    (same : v.mem = u.mem)
    (branch : Branch.PostAt pre v false (DirectMap.Enter.sp cursorDepth)
      (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth + 208)) :
    Install.Ready b v (a+4096) (offset i) word i (BitVec.ofNat 16 i) (table word i) := by
  obtain ⟨held,child,isa⟩ := Install.enterFields p enter same h.held h.child h.isa
  have obj := enter.object
  have req := enter.request
  have space : Walk.StackSpace u.mem := enter.space
  rw [←same] at obj req space
  exact ⟨small,Replace.fromBranchAt cursorRoom (by decide +kernel) space branch obj held.frame.aligned,
    req,held,child,h.region,index base small hi,Nat.lt_trans hi (count_lt small),
    by rw [slot,ite_eq_right (Nat.lt_irrefl i)],isa,guard small hi⟩

theorem Live.next (h : Live b src.mem a word i) (p : Plan b) (base : Cursor.Range b.limit)
    (small : Cursor.wide b.limit = false) (hi : i < count b)
    (sent : Loop.Sent s src cursorDepth (offset i) (left b i))
    (enter : DirectMap.Enter.Post src u (a+4096) cursorDepth b.limit (offset i))
    (same : v.mem = u.mem)
    (post : Install.Post b v t (a+4096) (offset i) word i (BitVec.ofNat 16 i))
    (fin : Install.Finished b src v t z (a+4096) (offset i) i) :
    Ready b z a word (i+1) := by
  have diff : a ≠ a+4096 := by
    intro eq
    exact (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq.symm)
  obtain ⟨held,parent,child,isa,cursor⟩ :=
    fin.retainedFromEntry post p enter same h.held h.root diff h.parent h.isa h.cursor
  have align := aligned base (Nat.le_of_lt hi)
  rw [Install.advanceAligned (l := .third) align] at cursor
  obtain ⟨_,ready,_,out⟩ := sent
  obtain ⟨_,stack,_,kept,space⟩ := fin.fields out.ra
  rw [selected base small hi] at ready out
  refine ⟨⟨h.root,h.region,?_,held,parent,?_,isa⟩,?_⟩
  · rw [offset_succ]
    exact cursor
  · rw [BitVec.ofNat_add]
    exact child
  rw [offset_succ,left_succ]
  exact loopAfter kept space stack ready out
end M0.Runtime.Kspace.Table.Boot.Linear
