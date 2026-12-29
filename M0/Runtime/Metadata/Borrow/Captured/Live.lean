import M0.Runtime.Metadata.Borrow.Captured.Lookup
import M0.Runtime.Metadata.Borrow.Choose.Link
import M0.Runtime.Metadata.Borrow.Allocate.Spec

/-! Live state shared by all levels of the descriptor loop. Neither the
pool nor the page index is tied to the first iteration. The current
table slot is supplied separately by each lookup. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Pools
open Allocation (Fields imageBank metaFrame)
open PadIntegral (Read)
open Unwind (rootSP)
open FrameMeta (metaSP trackedStart)

structure Slots (b : BootConfig) (m : Memory) : Prop where
  space : Walk.StackSpace m
  table : Read imageBank m (rootSP+8) 8 Acquire.table
  flags : Read imageBank m (rootSP+16) 8 Setup.leafFlags
  pages : Read imageBank m (rootSP+48) 8 (Descriptor.pages b)
  root : Read imageBank m (rootSP+56) 8 (KA.rootPageTable + Setup.direct)
  startPtr : Read imageBank m (rootSP+64) 8 (metaSP+16)
  basePtr : Read imageBank m (rootSP+72) 8 (metaSP+32)
  mask : Read imageBank m (rootSP+80) 8 Setup.indexMask
  ppnMask : Read imageBank m (rootSP+88) 8 Setup.ppnMask
  pad : Read imageBank m (rootSP+96) 8 4095
  start : Read imageBank m (metaSP+16) 8 (trackedStart b)
  source : Read imageBank m (metaSP+32) 8 (selectedCursor b).tail

structure LoopHeader (b : BootConfig) (c : Cursors) (s : State) (i : PAddr) : Prop
    extends Slots b s.mem where
  fields : Fields b s.mem c.low.tail 0 c.high.tail metaFrame
  untracked : Report.Word s.mem Reserve.tracking 8 0
  sp : s.regs.get 2 = rootSP
  info : s.regs.get 9 = Setup.info
  index : s.regs.get 20 = i
  allocator : s.regs.get 21 = KA.allocator
  window : s.regs.get 22 = Setup.metaBase
  linear : s.regs.get 23 = Setup.direct
  one : s.regs.get 25 = 1
  indexMask : s.regs.get 27 = Setup.indexMask
  gp : bootGP s.regs

structure Live (b : BootConfig) (c : Cursors) (s : State) (i : PAddr) : Prop
    extends LoopHeader b c s i where
  target : s.regs.get 18 = Index.target i (trackedStart b)
  delta : s.regs.get 19 = Index.delta i
  base : s.regs.get 24 = (selectedCursor b).tail

namespace Live
variable {b : BootConfig} {c : Cursors} {s t : State} {i : PAddr} {r : FreeRAM}

theorem reserve (h : Live b c s i) : Reserve.Ready s :=
  ⟨h.info,h.allocator,h.one,h.untracked,h.fields.flag,h.fields.active⟩

theorem choose (h : Live b c s i) (supply : Supply b c r) (lock : Reserve.Post s t) :
    Choose.Ready t c := by
  apply Choose.fromFields lock.allocator _ (lock.fields h.fields) supply
  have sp : t.regs.get 2 = rootSP := by rw [lock.regs]; exact h.sp
  rw [sp]
  exact ⟨h.pad.1,lock.writes.keep h.pad.2 (by decide +kernel)⟩

theorem afterReserve (h : Live b c s i) (lock : Reserve.Post s t) :
    t.regs.get 23 = Setup.direct := by rw [lock.regs]; exact h.linear

end Live
end M0.Runtime.Metadata.Borrow.Captured
