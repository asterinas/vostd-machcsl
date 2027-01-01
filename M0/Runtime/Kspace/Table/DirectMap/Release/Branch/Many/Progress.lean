import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Effects
import M0.Runtime.Kspace.Table.Cursor.Dfs.Step.Proof

/-! The decrement subtracts one stride from each endpoint.
The parent frame remains above every recursive store. -/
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

theorem Checked.args (h : Checked b t u d allow f i)
    (args : Scan.Args t a (i+1) j) : Scan.Args u a (i+1) j :=
  ⟨(h.keeps 21 (by decide)).trans args.count,(h.keeps 22 (by decide)).trans args.lower,
    (h.keeps 23 (by decide)).trans args.bound,(h.keeps 24 (by decide)).trans args.cursor⟩

theorem Checked.point (h : Checked b t u d allow f i) (old : Point t a r (i+1))
    (stride : t.regs.get 20 = r.depth.word) (more : r.first < i) :
    Point (Scan.lowerCursor u a i) a r i := by
  have previous (j : Nat) : Step.lower r (j+1) - r.depth.word = Step.lower r j := by
    rw [← Step.lowerAdd,BitVec.add_sub_cancel]
  refine ⟨Scan.lowerArgs (h.args old.args) more,?_,?_⟩
  · change u.regs.get 19 - u.regs.get 20 = _
    rw [h.keeps 19 (by decide),h.keeps 20 (by decide),stride,old.current,Nat.add_sub_cancel]
    cases i with
    | zero => omega
    | succ j => exact previous j
  change u.regs.get 26 - u.regs.get 20 = _
  rw [h.keeps 26 (by decide),h.keeps 20 (by decide),stride,old.following,previous]

theorem Loop.advance (cur : Loop b s t a d r allow f (i+1)) (p : Plan b) (room : Enter.Room d)
    (lo : r.first ≤ i) (out : Checked b t u d allow f i) :
    Loop b s (Scan.lowerCursor u a i) a d r allow f i := by
  have prev := (Scan.lowered u a i).keeps
  have same (k : BitVec 5) (hk : k ∈ [2,3,4,8,9,18,20,25,27]) :
      (Scan.lowerCursor u a i).regs.get k = t.regs.get k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (prev _ (by decide)).trans (out.keeps _ (by decide))
  refine ⟨(same 2 (by decide)).trans cur.stack,(same 3 (by decide)).trans cur.gp,
    (same 4 (by decide)).trans cur.tp,?_,(same 8 (by decide)).trans cur.node,
    (same 9 (by decide)).trans cur.high,(same 18 (by decide)).trans cur.low,
    (same 20 (by decide)).trans cur.stride,(same 25 (by decide)).trans cur.bias,
    (same 27 (by decide)).trans cur.mask,
    out.point (cur.point (Nat.lt_succ_of_le lo)) cur.stride,?_,?_⟩
  · change Callee.Frame.Saved _ _ _ u.mem
    rcases out.edits with eq | effect
    · rw [eq]; exact cur.saved
    exact effect.saved p room cur.saved
  · change Edits _ _ _ _ u.mem
    rcases out.edits with eq | effect
    · rw [eq]; exact cur.edits
    exact .seq cur.edits (effect.raise (by omega))
  intro j first upper
  change Released _ u.mem _ _ _
  by_cases same : i = j
  · subst j; exact out.released
  have old := cur.cleared j (by omega) upper
  rcases out.edits with eq | effect
  · rw [eq]; exact old
  exact old.transfer effect p (Nat.le_trans (Nat.sub_le _ _) room.upper)

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
