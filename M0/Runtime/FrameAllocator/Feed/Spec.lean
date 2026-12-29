import M0.Runtime.FrameAllocator.Feed.Code
import M0.Runtime.FrameAllocator.Take.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Before calling the frame allocator, the logger receives a reference
to the stack range. Give the pair, formatting arguments and source
location precise offsets, including the two narrow writes. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open Take (stack)
open Iris

structure Range (m : Memory) (sp lo hi : PAddr) : Prop where
  lo : Word m (physical (sp+0x170)) 8 lo
  hi : Word m (physical (sp+0x178)) 8 hi

def Log.sourceLine {width : Nat} := BitVec.signExtend width (rv_addi% KA.allocatorSnapshot [rv_pc% KA.frameAllocatorInit [232]])

structure Record (m : Memory) (sp lo hi : PAddr) : Prop extends Range m sp lo hi where
  enabled : Word m (physical (sp+0x180)) 8 1
  zero : Word m (physical (sp+0x188)) 8 0
  format : Word m (physical (sp+0x190)) 8 Log.formatPtr
  args : Word m (physical (sp+0x198)) 8 (sp+Log.argOffset)
  modulePtr : Word m (physical (sp+0x1a0)) 8 Log.moduleAddr
  moduleLen : Word m (physical (sp+0x1a8)) 8 0x1a
  filePtr : Word m (physical (sp+0x1b0)) 8 Log.fileAddr
  fileLen : Word m (physical (sp+0x1b8)) 8 0x3d
  line : Word m (physical (sp+0x1c0)) 4 Log.sourceLine
  level : Word m (physical (sp+0x1c4)) 1 6
  value : Word m (physical (sp+Log.argOffset)) 8 (sp+0x170)
  display : Word m (physical (sp+0x1d0)) 8 KA.fmtRange

structure Saved (m : Memory) (sp : PAddr) (r : RegMap) : Prop where
  resume : Word m (physical (sp+8)) 8 (r.get 15)
  left : Word m (physical (sp+0xc0)) 8 (r.get 20)
  right : Word m (physical (sp+0xc8)) 8 (r.get 21)
  count : Word m (physical (sp+0xd0)) 8 (r.get 30)
  index : Word m (physical (sp+0x138)) 8 (r.get 19)

structure Log.Ready (s : State) (lo hi : PAddr) : Prop where
  sp : s.regs.get 2 = stack
  ra : s.regs.get 1 = 6
  lo : s.regs.get 11 = lo
  hi : s.regs.get 16 = hi
  space : Walk.StackSpace s.mem
  level : Word s.mem Logger.logPA 1 8

structure Log.Post (s t : State) (lo hi : PAddr) : Prop where
  sp : t.regs.get 2 = stack
  ra : t.regs.get 1 = Feed.entry
  a0 : t.regs.get 10 = stack + 0x180
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  saved : Saved t.mem stack s.regs
  record : Record t.mem stack lo hi
  shape : Shape s.mem t.mem
  keep : ∀ {a k v}, Word s.mem a k v → apart (physical (stack+8)) 8 a k →
    apart (physical (stack+0xc0)) 24 a k → apart (physical (stack+0x138)) 8 a k →
    apart (physical (stack+0x170)) 104 a k → Word t.mem a k v

/-- Trait object, followed through its vtable to the selected method. -/
structure Method (m : Memory) (data table pc : PAddr) : Prop where
  object : Word m (physical KA.frameAllocatorRef) 8 data
  vtable : Word m (physical (KA.frameAllocatorRef+8)) 8 table
  slot : Word m (physical (table+0x28)) 8 pc
  legal : Early.legal (table+0x28) 8 imageBank = true
  aligned : jumpPc pc = pc

structure Ready (s : State) (lo hi data table pc : PAddr) : Prop where
  sp : s.regs.get 2 = stack
  range : Range s.mem stack lo hi
  method : Method s.mem data table pc
  ordered : lo ≤ hi

structure Post (s t : State) (lo hi data : PAddr) : Prop where
  mem : t.mem = s.mem
  ra : t.regs.get 1 = returnPC
  allocator : t.regs.get 10 = data
  base : t.regs.get 11 = lo
  bytes : t.regs.get 12 = hi - lo
  stop : t.regs.get 16 = hi
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,14,16] → t.regs.get k = s.regs.get k

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def Log.contract (cpu : CPU) (s : State) (lo hi : PAddr) : Binary.Contract GF :=
  Segment.contract cpu Log.entry Log.exitPC Log.sites s (fun t => Log.Post s t lo hi)

def contract (cpu : CPU) (s : State) (lo hi data pc : PAddr) : Binary.Contract GF :=
  Segment.contract cpu entry pc sites s (fun t => Post s t lo hi data)

end M0.Runtime.FrameAllocator.Feed
