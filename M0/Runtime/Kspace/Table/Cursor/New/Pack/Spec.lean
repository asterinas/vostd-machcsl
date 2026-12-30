import M0.Runtime.Kspace.Table.Cursor.New.Pack.Code
import M0.Runtime.Kspace.Table.Cursor.Lock.Enter

/-! The return value contains exactly one live guard. The payloads
of inactive variants are arbitrary words previously on the stack. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a limit : PAddr} {d : Nat} {m m' : Memory}

def selected (limit : PAddr) : Nat := if wide limit then 3 else 2
def active (limit : PAddr) (i : Nat) : PAddr := if i = selected limit then 1 else 0

structure Ready (s : State) (a limit : PAddr) (d : Nat) : Prop where
  layout : Layout d
  stack : s.regs.get 2 = sp d
  level : s.regs.get 8 = Cursor.level limit
  descriptor : s.regs.get 22 = Slot.va a 0
  locals : Locals s.mem limit d
  space : Walk.StackSpace s.mem

structure Post (s t : State) (a limit : PAddr) (d : Nat) : Prop where
  stack : t.regs.get 2 = sp d
  level : t.regs.get 8 = Cursor.level limit
  output : t.regs.get 5 = Stack.addr d + 208
  locals : Locals t.mem limit d
  space : Walk.StackSpace t.mem
  keeps : ∀ k : BitVec 5, k ∉ [5,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem (physical (sp d + 64)) 64
  result : ∀ i < 4, t.regs.get (BitVec.ofNat 5 (10 + 2 * i)) = active limit i
  descriptor : t.regs.get (if wide limit then 17 else 15) = Slot.va a 0

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a limit : PAddr) (d : Nat) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry exitPC sites s (fun t => Post s t a limit d)

end M0.Runtime.Kspace.Table.Cursor.New.Pack
