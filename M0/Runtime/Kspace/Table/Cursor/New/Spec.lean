import M0.Runtime.Kspace.Table.Cursor.New.Code
import M0.Runtime.Kspace.Table.Cursor.Find.Spec
import M0.Runtime.Kspace.Pool.Finish.Callback

/-! The cursor frame is allocated below the caller's stack. This
contract fixes neither the original page address nor the RAM limit.
The remaining registers and arbitrary fields outside the frame are
available to later calls. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)

open Iris

def sizeBytes : BitVec 12 := 240
def sp (d : Nat) := Stack.addr (d-240)
def fromPA (d : Nat) := physical (sp d)
def indexMask : PAddr := (-4096 : PAddr) >>> 6
def descriptorBias : PAddr := (1 : PAddr) <<< 51

structure Ready (s : State) (root limit : PAddr) (d : Nat) : Prop
    extends Cursor.Args s root limit d where
  room : Cursor.Room d
  depth : 240 ≤ d
  aligned : root.toNat % 4096 = 0
  space : Walk.StackSpace s.mem

/-- The two callers save different source locations and exclusive bounds. -/
structure FrameArgs (m : Memory) (d : Nat) (source hi : PAddr) : Prop where
  output : Read imageBank m (sp d + 8) 8 (Stack.addr d + 208)
  ending : Read imageBank m (sp d + 16) 8 hi
  bias : Read imageBank m (sp d + 24) 8 descriptorBias
  offset : Read imageBank m (sp d + 32) 8 Pool.Finish.Drop.bias
  mask : Read imageBank m (sp d + 40) 8 indexMask
  token : Read imageBank m (sp d + 48) 8 (Stack.addr d + 327)
  location : Read imageBank m (sp d + 56) 8 source

abbrev Locals (m : Memory) (limit : PAddr) (d : Nat) :=
  FrameArgs m d Cursor.location (direct limit)

structure Post (s t : State) (root limit : PAddr) (d : Nat) : Prop where
  find : Find.Ready t root limit
  bias : t.regs.get 25 = Setup.metaBase
  stack : t.regs.get 2 = sp d
  keeps : ∀ i : BitVec 5, i ∉ [2,8,9,10,11,12,13,14,15,19,20,21,23,24,25,26] →
    t.regs.get i = s.regs.get i
  saved : Callee.Frame.Saved sizeBytes (sp d) s.regs t.mem
  locals : Locals t.mem limit d
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (fromPA d) 240

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (root limit : PAddr) (d : Nat) :
    Binary.Contract GF :=
  Borrow.Segment.contract cpu entry exitPC sites s (fun t => Post s t root limit d)

end M0.Runtime.Kspace.Table.Cursor.New
