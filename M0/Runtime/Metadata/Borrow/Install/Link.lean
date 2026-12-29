import M0.Runtime.Metadata.Borrow.Install.Proof
import M0.Runtime.Metadata.Borrow.Allocate.Spec
import M0.Runtime.Metadata.Borrow.Reserve.Spec
import M0.Runtime.Metadata.Borrow.Index.Spec
import M0.Runtime.Metadata.Borrow.Lookup.Spec
import M0.Runtime.Metadata.Borrow.Captured.Pointer

/-! Recover the SP, tag, destination and address check after taking the
allocator lock, reserving a physical frame and clearing it. -/
namespace M0.Runtime.Metadata.Borrow.Install
open MachCSL M0.Early Pools Allocation
open Reserve (Level)
open Unwind (rootSP)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {s t u v w x y z : State} {a pa : PAddr} {b : BootConfig} {c : Cursors}
    {bank : RamBank} {l : Level}

theorem afterClear (sp : w.regs.get 2 = rootSP) (space : Walk.StackSpace w.mem)
    (one : w.regs.get 25 = 1) (access : legal (w.regs.get 26) 8 bank = true)
    (addr : physical (w.regs.get 26) = pa)
    (reserve : Reserve.Post w x) (allocate : Allocate.Post x y c l)
    (hit : (c.step 4096).1 = some a) (cleared : Memset.Post y z) (page : Page b a) :
    Ready bank z a pa := by
  have cursor : z.regs.get 26 = w.regs.get 26 := by
    rw [cleared.preserve 26 (by decide),allocate.keeps 26 (by decide),reserve.regs]; rfl
  refine ⟨?_,?_,?_,?_,Captured.guard page,by rw [cursor]; exact access,by rw [cursor]; exact addr⟩
  · rw [cleared.preserve 25 (by decide),allocate.keeps 25 (by decide),reserve.regs]
    exact one
  · rw [cleared.preserve 27 (by decide)]
    exact (allocate.page hit).2
  · rw [cleared.sp,allocate.keeps 2 (by decide),reserve.regs]
    exact sp
  rw [cleared.mem]
  exact fun inside => allocate.writes.has (reserve.writes.has (space inside))

theorem afterMemset {n ptr startPtr start root base : PAddr}
    (sp : s.regs.get 2 = rootSP) (space : Walk.StackSpace s.mem)
    (captured : Capture.Post s t n) (setup : Setup.Post t u ptr startPtr)
    (index : Index.Post u v start root) (slot : Lookup.Ready v ptr base pa)
    (lookup : Lookup.Post v w base 0)
    (reserve : Reserve.Post w x) (allocate : Allocate.Post x y c l)
    (hit : (c.step 4096).1 = some a) (cleared : Memset.Post y z) (page : Page b a) :
    Ready imageBank z a pa := by
  refine afterClear ?_ ?_ ?_ ?_ ?_ reserve allocate hit cleared page
  · rw [lookup.regs,index.regs,setup.regs,captured.regs]
    exact sp
  · rw [lookup.mem,index.mem]
    exact fun inside => setup.shape.has (captured.writes.has (space inside))
  · rw [lookup.regs,index.regs,setup.regs]
    rfl
  · rw [lookup.cursor]
    exact slot.access
  rw [lookup.cursor]
  exact slot.addr

end M0.Runtime.Metadata.Borrow.Install
