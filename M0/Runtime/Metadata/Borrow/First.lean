import M0.Runtime.Metadata.Borrow.Cells
import M0.Runtime.Metadata.Borrow.Preserve
import M0.Runtime.Metadata.Borrow.Guard.Spec

/-! State of the boot page table on its first borrow. The stack
epilogues, allocator stores, descriptor initialization, borrow frame
and guard update all preserve these distinct fields. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)
open Report (Word)

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u out : State} {m rest : Memory} {q : RegMap}
    {xs ys data : Bytes} {n : Nat} {x : BitVec 32}

namespace FirstCells

theorem release (h : FirstCells (Node.Cpus.memory xs m))
    (released : Format.Console.Unlock.Post b ys m q rest) :
    FirstCells (frame q ys rest).mem := by
  apply (h.newStack ys).move
  intro a k value cell old
  apply released.writes.keep old
  cases cell <;> decide +kernel

theorem descriptors (h : FirstCells s.mem) (p : Plan b) (d : Descriptor.Through b s data t n) :
    FirstCells t.mem := by
  apply h.move
  intro a k value cell word
  exact preserved p d word (by cases cell <;> decide +kernel)

theorem borrow (h : FirstCells t.mem) (sp : t.regs.get 2 = FrameMeta.metaSP) (post : Post t u) :
    FirstCells u.mem := by
  apply h.move
  intro a k value cell word
  exact post.offFrame sp word (by cases cell <;> decide +kernel)

theorem inc (h : FirstCells u.mem) (gp : bootGP u.regs) (post : Guard.Post x u out) :
    FirstCells out.mem := by
  apply h.move
  intro a k value cell word
  apply post.writes.keep word
  rw [Guard.counter,show u.regs.get 3 = KA.cpuLocal from gp]
  cases cell <;> decide +kernel

end FirstCells

theorem firstAfterGuard (p : Plan b) (before : FirstCells s.mem) (base : bootGP s.regs)
    (done : Descriptor.Through b s data t n)
    (called : Post t u) (updated : Guard.Post x u out) :
    bootGP out.regs ∧ FirstCells out.mem := by
  have gp : bootGP u.regs := by
    unfold bootGP
    rw [called.regs]
    exact done.gp.trans base
  constructor
  · unfold bootGP
    rw [updated.regs]
    exact gp
  exact ((before.descriptors p done).borrow done.stack called).inc gp updated

end M0.Runtime.Metadata.Borrow
