import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Progress

/-! Test a leaf or return from a level-one call before
decrementing the common cursor. Child lock bytes need only be addressable. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

namespace Many
variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w z : State} {a child q : PAddr} {d i j n : Nat}
    {r : Slice} {f : Bytes} {m m' : Memory}

theorem Checked.ofLeaf (s : State) (leaf : Scan.Leaf (Table.Enter.selected f i)) :
    Checked b s (Scan.tested s (Table.Enter.selected f i)) d allow f i := by
  refine ⟨?_,.inl rfl,.inl leaf⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Checked.ofReturn (sent : Branch.Post t u child r i)
    (ret : Returned b u v child (d-112) allow) (ok : allow child)
    (slot : Table.Enter.selected f i = Encode.encoded child 0) (frame : Slot.Frame b child) :
    Checked b t v d allow f i := by
  refine ⟨?_,.inr ?_,.inr ⟨child,ok,slot,frame,ret.unlocked⟩⟩
  · intro k hk
    by_cases gp : k = 3
    · subst k; exact ret.gp.trans (sent.keeps 3 (by decide))
    by_cases tp : k = 4
    · subst k; exact ret.tp.trans (sent.keeps 4 (by decide))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | contradiction | exact (ret.regs _ (by decide)).trans (sent.keeps _ (by decide))
  rw [← sent.mem]
  exact ret.edits

theorem Loop.branch (cur : Loop b s t a d r allow f (i+1)) (h : Ready b s a d r allow f)
    (p : Plan b) (lo : r.first ≤ i) (hi : i < r.stop)
    (slot : Table.Enter.selected f i = Encode.encoded child 0) (fits : Encode.Fits child) :
    Branch.Ready b t a child r i f := by
  have atSlot := cur.point (Nat.lt_succ_of_le lo)
  exact ⟨h.frame,h.region,atSlot.args,Nat.lt_of_lt_of_le hi (Slice.indices h.valid).2,
    slot,fits,cur.node,keepLevel cur.edits p h.room.upper h.frame h.level,
    cur.low,cur.high,atSlot.current,atSlot.following,cur.bias,cur.mask⟩

theorem Loop.base (cur : Loop b s t a d r allow f (i+1)) (h : Ready b s a d r allow f)
    (p : Plan b) (sent : Branch.Post t u child r i) (frame : Slot.Frame b child)
    (level : Word s.mem (Slot.pa b child 0 + 3) 1 1) (flag : Has s.mem (Unlock.flag b child) 1) :
    Base.Input b u child (d-112) := by
  refine ⟨Call.room h.room h.depth,(sent.keeps 2 (by decide)).trans cur.stack,
    ?_,frame,sent.ptr,?_,?_⟩
  · rw [sent.mem]
    exact fun hit => cur.edits.has (h.space hit)
  · rw [sent.mem]
    exact keepLevel cur.edits p h.room.upper frame level
  rw [sent.mem]
  exact cur.edits.has flag

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
