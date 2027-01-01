import M0.Runtime.Kspace.Table.DirectMap.Loop.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec

/-! Recover the saved iterator registers after CursorMut::map.
The actual ABI slot list covers both compiler register allocations. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t u : State} {d : Nat} {pa va n limit : PAddr} {c : Mapper} {l : Page}

theorem afterPageAt
    (kept : ∀ k ∈ DirectMap.Enter.slots.map Prod.fst, t.regs.get k = s.regs.get k)
    (space : Walk.StackSpace t.mem) (stack : t.regs.get 2 = Stack.addr d)
    (ready : Invoke.Next.ReadyAt c u d pa va n l)
    (sent : Invoke.Next.PostAt c u s d pa va n l) :
    ReadyAt c t d (pa + l.word) (va + l.word) (n - l.word) := by
  have restored (k : BitVec 5) (slot : k ∈ DirectMap.Enter.slots.map Prod.fst)
      (safe : k ∉ [1,10,11,Mapper.len c,Mapper.virt c,Mapper.ahead c]) :
      t.regs.get k = u.regs.get k :=
    (kept k slot).trans (sent.keeps k safe)
  refine ⟨ready.room,space,stack,
    (kept (Mapper.ahead c) ?_).trans sent.following,
    (kept (Mapper.len c) ?_).trans sent.size,
    (kept (Mapper.virt c) ?_).trans sent.target,
    (restored (Mapper.step c) ?_ ?_).trans ready.stride,
    (restored (Mapper.flags c) ?_ ?_).trans ready.flags,
    (restored (Mapper.kind c) ?_ ?_).trans ready.kind,
    (restored (Mapper.present c) ?_ ?_).trans ready.present⟩
  all_goals cases c <;> decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Loop
