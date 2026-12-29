import M0.Runtime.FrameAllocator.WriteLog.Spec
import M0.Runtime.Format.Epilogue.Spec
import M0.Runtime.Format.Unlock.Spec

/-! Contract of the shared logger epilogue at both logging sites.
The formatter may use the stack below the logger's frame. -/
namespace M0.Runtime.FrameAllocator.Release
open MachCSL M0.Early Allocation Iris
open Report (Word)
open M0.Runtime.Format.Console.Unlock (entry sites)

structure Returned (t u : State) (d : WriteLog.Place := .allocator) : Prop where
  result : Format.Console.Returned t.regs u.regs d.stack
  gp : u.regs.get 3 = t.regs.get 3
  writes : Writes t.mem u.mem initStackPA d.top

structure Ready (s u : State) (d : WriteLog.Place := .allocator) : Prop where
  sp : u.regs.get 2 = d.stack
  port : u.regs.get 8 = KA.serialPort
  disabled : u.regs.get 9 = 0
  ok : u.regs.get 10 = 0
  serial : Word u.mem Rust.serialPA 4 0x102
  saved : WriteLog.Saved u.mem s.regs d
  ra : s.regs.get 1 = d.ra

structure Post (s u v : State) (d : WriteLog.Place := .allocator) : Prop where
  stack : v.regs.get 2 = d.caller
  ra : v.regs.get 1 = d.ra
  s0 : v.regs.get 8 = s.regs.get 8
  s1 : v.regs.get 9 = s.regs.get 9
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9] → v.regs.get k = u.regs.get k
  serial : Word v.mem Rust.serialPA 4 2
  writes : Writes u.mem v.mem Rust.serialPA 4

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s u : State)
    (d : WriteLog.Place := .allocator) : Binary.Contract GF :=
  Metadata.Borrow.Segment.contract cpu entry d.ra sites u (fun v => Post s u v d)

end M0.Runtime.FrameAllocator.Release
