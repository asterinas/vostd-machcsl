import M0.Runtime.Kspace.Table.DirectMap.Loop.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Kspace.Table.Cursor.Entry

/-! Recover the direct-map iterator from the request sent to the last
call and the register values restored at its return. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {t u z : State} {pa n : PAddr}

theorem loopAfterPage {d : Nat} {l : Page}
    (kept : ∀ k ∈ DirectMap.Enter.slots.map Prod.fst, t.regs.get k = z.regs.get k)
    (space : Walk.StackSpace t.mem) (stack : t.regs.get 2 = Stack.addr d)
    (ready : Invoke.Next.Ready u d pa (direct pa) n l)
    (sent : Invoke.Next.Post u z d pa (direct pa) n l) :
    Loop.Ready t d (pa + l.word) (n - l.word) := by
  refine ⟨ready.room,space,stack,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (kept 25 (by decide +kernel)).trans sent.following
  · exact (kept 19 (by decide +kernel)).trans sent.size
  · rw [direct_add]
    exact (kept 20 (by decide +kernel)).trans sent.target
  · exact (kept 21 (by decide +kernel)).trans ((sent.keeps 21 (by decide)).trans ready.stride)
  · exact (kept 22 (by decide +kernel)).trans ((sent.keeps 22 (by decide)).trans ready.flags)
  · exact (kept 23 (by decide +kernel)).trans ((sent.keeps 23 (by decide)).trans ready.kind)
  exact (kept 24 (by decide +kernel)).trans ((sent.keeps 24 (by decide)).trans ready.present)

theorem loopAfter
    (kept : ∀ k ∈ DirectMap.Enter.slots.map Prod.fst, t.regs.get k = z.regs.get k)
    (space : Walk.StackSpace t.mem) (stack : t.regs.get 2 = Stack.addr cursorDepth)
    (ready : Invoke.Next.Ready u cursorDepth pa (direct pa) n (.large .third))
    (sent : Invoke.Next.Post u z cursorDepth pa (direct pa) n (.large .third)) :
    Loop.Ready t cursorDepth (pa + 2^30) (n - 2^30) := by
  have result := loopAfterPage kept space stack ready sent
  rw [show (Page.large .third).word = (2^30 : PAddr) by decide +kernel] at result
  exact result

end M0.Runtime.Kspace.Table.Boot
