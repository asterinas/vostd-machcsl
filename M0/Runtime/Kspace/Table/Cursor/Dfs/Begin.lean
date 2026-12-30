import M0.Runtime.Kspace.Table.Cursor.Dfs.Open
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Link
import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Spec
import M0.Runtime.Kspace.Table.Cursor.Approach.Lock

/-! Bridge the initial lock and the DFS call, keeping the parent
stack depth and the chosen page independent of the boot image. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s t : State} {a child limit : PAddr} {x : BitVec 32}
    {d : Nat} {f : Bytes}

theorem beginCall (p : Plan b) (h : Approach.Ready b.ram s a limit child x d f)
    (locked : Approach.Locked b s t a limit child x d) (depth : 368 ≤ d) :
    Start.Ready b t (Find.chosen a limit child) (d-240) (slice limit) ∧
    Empty.exitPC t = Lock.returnPC := by
  obtain ⟨_,_,⟨_,_,start,frame,walk⟩,cell,post⟩ := locked
  have ready := Lock.fromCaller p h.toReady start frame walk cell h.depth
  refine ⟨fromLock p ready post h.range depth,?_⟩
  rw [Empty.exitPC,post.ra]
  decide +kernel

end M0.Runtime.Kspace.Table.Cursor.Dfs
