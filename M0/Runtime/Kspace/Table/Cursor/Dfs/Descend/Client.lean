import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Bounds

/-! The decode result and the current loop point supply the call.
The returned state satisfies the ordinary DFS entry contract,
including the smaller stack depth and the exact child bounds. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u v : State} {a z : PAddr}
    {d i : Nat} {x : BitVec 32} {r : Slice} {l : Depth}

theorem fromDecode (out : Decode.Post s t a) (pt : Step.Point s z r i)
    (room : Start.Room d) (stack : s.regs.get 2 = Start.sp d)
    (space : Walk.StackSpace s.mem) (lo : s.regs.get 9 = r.low)
    (hi : s.regs.get 8 = r.high) (node : Cursor.Node b s.mem a l.level) :
    ∃ x, Ready b t a d r i l x := by
  obtain ⟨x,lock,clear⟩ := node.unlocked
  exact ⟨x,room,(out.keeps 2 (by decide)).trans stack,by rw [out.mem]; exact space,
    out.ptr,node.frame,by rw [out.mem]; exact node.level,by rw [out.mem]; exact lock,
    clear,(out.keeps 9 (by decide)).trans lo,(out.keeps 8 (by decide)).trans hi,
    (out.keeps 20 (by decide)).trans pt.current,(out.keeps 24 (by decide)).trans pt.following⟩

theorem Post.next (post : Post b s t a d r i l x) (ready : Ready b s a d r i l x)
    (room : 256 ≤ d) (parent : r.Valid) (inside : r.first ≤ i) (more : i < r.stop)
    (rank : r.depth.width = 512 * l.width)
    (bound : r.base.toNat + r.stop * r.depth.width < 2^64) :
    Start.Ready b t a (d-128) (child r i l) := by
  have := ready.room.aligned
  have := ready.room.upper
  have small : Start.Room (d-128) := ⟨by omega,by omega,by omega⟩
  have off : (physical (Start.sp d + 16)).toNat =
      initStackPA.toNat + (d-128+16) := (ready.room.slot 16).2
  exact ⟨⟨small,post.stack,post.space,by rw [post.desc]; exact post.ptr,
    by rw [post.desc,off]; omega,ready.frame,post.level⟩,post.base,post.low,post.high,
    validChild parent inside more rank bound⟩

theorem childBound (parent : r.Valid) (inside : r.first ≤ i) (more : i < r.stop)
    (rank : r.depth.width = 512 * l.width)
    (bound : r.base.toNat + r.stop * r.depth.width < 2^64) :
    (child r i l).base.toNat + (child r i l).stop * (child r i l).depth.width < 2^64 := by
  have valid := validChild parent inside more rank bound
  have small := Nat.mul_le_mul_right l.width (Start.Slice.indices valid).2
  have stop := Nat.mul_le_mul_right r.depth.width (show i+1 ≤ r.stop from more)
  rw [Nat.add_mul,Nat.one_mul] at stop
  change (Step.lower r i).toNat + (child r i l).stop * l.width < _
  rw [lowerNat (Nat.le_of_lt more) (Start.Slice.indices parent).2 bound]
  omega

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
