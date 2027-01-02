import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Link
import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Code

/-! A guard is selected at level two, or at level one when the
interval also fits a single 2 MiB slot and requests the lower level.
The residual inventory tracks exactly the number of frames consumed. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Linear.Fill
variable {r : FreeRAM} {real : BootImage}

def innerSlot (v : PAddr) := v.toNat / 2^21 % 512

def deeper (b : BootConfig) : Bool :=
  decide (descriptorLevel b = 1 ∧
    innerSlot (descriptorStart b) = innerSlot (descriptorEnd b + (-1)))

def choice (b : BootConfig) : Cursor.New.Pack.Guard :=
  if deeper b then .atIndex 0 else .atIndex 1

def grandchild (b : BootConfig) (r : FreeRAM) (a : PAddr) : PAddr :=
  (reserve b r a).pending.tail.headD 0

def guardPage (b : BootConfig) (r : FreeRAM) (a : PAddr) : PAddr :=
  if deeper b then grandchild b r a else child b r a

def innerPage (b : BootConfig) (r : FreeRAM) (a : PAddr) : Bytes :=
  installed (innerSlot (descriptorStart b)) (grandchild b r a)

def inventory (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  Cached.spend (reserve b r a) (if deeper b then 2 else 1)

def resultPool (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (inventory b r a).pool

def residual [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (b : BootConfig) (real : BootImage) (r : FreeRAM) (a : PAddr) : IProp GF :=
  if deeper b then iprop(block (child b r a) 4096 (innerPage b r a) ∗ real.pool (resultPool b r a).free)
  else real.pool (resultPool b r a).free

structure Locked (img : Image) (b : BootConfig) (t z : State) (r : FreeRAM) (a word : PAddr) : Prop where
  stack : z.regs.get 2 = Cursor.New.sp cursorDepth
  gp : z.regs.get 3 = t.regs.get 3
  start : z.regs.get 19 = descriptorStart b
  descriptor : z.regs.get 22 = Slot.va (guardPage b r a) 0
  held : Cursor.Lock.HeldAt b z.mem (guardPage b r a) ((choice b).level.setWidth 8)
  count : Word z.mem (Slot.pa b (guardPage b r a) 0) 2 0
  mapped : Memset.Region b.ram (guardPage b r a) 4096
  space : Walk.StackSpace z.mem
  locals : Cursor.New.FrameArgs z.mem cursorDepth DirectMap.Next.location (descriptorEnd b)
  saved : ∀ {q}, Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp cursorDepth) q t.mem →
    Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp cursorDepth) q z.mem
  stock : Stock img b z.mem (inventory b r a).pending.reverse (inventory b r a).count word a
  usable : Cached.Usable b a (inventory b r a)
  away : guardPage b r a ∉ (inventory b r a).pending.reverse
  waiting : Waiting b z.mem a (guardPage b r a) (inventory b r a)

theorem enough (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    3 ≤ (inventory b r a).pending.length := by
  rw [inventory,Cached.spend_pending,List.length_drop]
  have bound := reserveSize b r a
  split <;> omega

def finishRows := Cursor.Child.Advance.extra ++ Cursor.Find.rows ++ Cursor.Lock.suffixRows ++
  Cursor.Child.rows ++ rows

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
