import M0.Runtime.Metadata.Callee.Epilogue
import M0.Runtime.Kspace.Pool.Finish.Callback

/-! The release store publishes the unused sentinel. It preserves
all five stack words, so the three saved registers can be restored
and the original return address can be used without fixing the caller. -/
namespace M0.Runtime.Kspace.Pool.Finish.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {s : State} {a sp ret : PAddr}

def published (b : BootConfig) (s : State) (a sp : PAddr) : State :=
  ⟨(released s a sp).regs,put (Slot.pa b a 5) 8 (-1) (released s a sp).mem⟩

def restored (r q : RegMap) :=
  (Borrow.Finish.restored r q slots).set 2 (r.get 2)

def returned (b : BootConfig) (s : State) (a sp : PAddr) : State :=
  ⟨restored s.regs (released s a sp).regs,(published b s a sp).mem⟩

theorem saved (p : Plan b) (h : Ready b s a sp ret)
    (i : Nat) (v x : PAddr) (cell : (writes s.regs a sp)[i]? = some (v,x) := by rfl) :
    Read imageBank (published b s a sp).mem v 8 x := by
  have rd := StackStores.read h.slots h.layout.apart i v x cell
  have hit : v ∈ places sp := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? cell)
  have bound := of_decide_eq_true (List.all_eq_true.mp h.layout.bounds _ hit)
  have mem : (released s a sp).mem = install s.mem (writes s.regs a sp) := sentMem s a sp
  have prev : Report.Word (released s a sp).mem (physical v) 8 x := by
    rw [mem]
    exact rd.2
  exact ⟨rd.1,other prev (.inr (Nat.le_trans bound.2 (before h.layout p h.frame 5 (by decide)))) _⟩

theorem registers (p : Plan b) (h : Ready b s a sp ret) :
    ∀ c ∈ slots, Read imageBank (published b s a sp).mem
      (frame sp + c.2.signExtend 64) 8 (s.regs.get c.1) := by
  intro c hc
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact saved p h 0 _ _
  · exact saved p h 1 _ _
  exact saved p h 2 _ _

theorem popAt {r q : RegMap} {m : Memory} (stack : q.get 2 = frame sp)
    (initial : r.get 2 = sp) (ra : jumpPc (r.get 1) = ret)
    (words : ∀ c ∈ slots, Read imageBank m (frame sp + c.2.signExtend 64) 8 (r.get c.1)) :
    Early.run popPC ⟨q,m⟩ pop imageBank = some (ret,⟨restored r q,m⟩) := by
  refine Callee.Epilogue.run (r := r) (q := q) (size := 48) (slots := slots)
    (by kernel_rfl) (by rw [stack]; exact words) ?_ ra
  rw [stack,frame,initial,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem popRun (p : Plan b) (h : Ready b s a sp ret) :
    Early.run popPC (published b s a sp) pop imageBank = some (ret,returned b s a sp) :=
  popAt (q := (released s a sp).regs) rfl h.spAt h.ra (registers p h)

theorem keeps (b : BootConfig) (s : State) (a sp : PAddr)
    (i : BitVec 5) (hi : i ∉ [10,11,12,13]) :
    (returned b s a sp).regs.get i = s.regs.get i := by
  by_cases special : i ∈ [1,2,8,9]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at special
    rcases special with rfl | rfl | rfl | rfl <;> rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi special
  obtain ⟨q1,q2,q8,q9⟩ := special
  obtain ⟨q10,q11,q12,q13⟩ := hi
  simp only [returned,restored,slots,Borrow.Finish.restored,released,sent,dispatched,
    computed,loaded,pushed,State.set,RegMap.get,RegMap.set,ite_eq_right q1,ite_eq_right q2,
    ite_eq_right q8,ite_eq_right q9,ite_eq_right q10,ite_eq_right q11,ite_eq_right q12,ite_eq_right q13]

theorem postOf (p : Plan b) (h : Ready b s a sp ret) :
    Post b s (returned b s a sp) a sp := by
  have mem : (released s a sp).mem = install s.mem (writes s.regs a sp) := sentMem s a sp
  have changes : Writes s.mem (released s a sp).mem (base sp) 40 := by
    rw [mem]
    exact footprint h.layout s a
  exact ⟨keeps _ _ _ _,same (changes.has ⟨_,h.ref⟩) _,
    (saved p h 3 (frame sp + 8) (a + Setup.direct)).2,
    (saved p h 4 (frame sp + 16) (a + Setup.direct + 4096)).2,_,changes,rfl⟩

end M0.Runtime.Kspace.Pool.Finish.Drop
