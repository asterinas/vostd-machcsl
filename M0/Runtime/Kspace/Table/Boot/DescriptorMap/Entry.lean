import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Outcome
import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec

/-! The first mapping uses the level of the selected guard. An
interval crossing a slot boundary can therefore require descending
from a higher level than the width selected by largest_pages. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {r : FreeRAM} {parent : PAddr}
    {x : BitVec 32} {i d : Nat} {xs : List PAddr}

def livePage (b : BootConfig) : DirectMap.Page :=
  if lower b then
    if Allocate.deeper b then .base else .large .second
  else .large .third

theorem liveTag (small : Cursor.wide b.limit = false) :
    (livePage b).tag = (guard b).level := by
  unfold livePage guard Allocate.choice
  cases top : lower b <;> cases last : Allocate.deeper b <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,Cursor.New.Pack.directGuard,Cursor.level,small] <;>
    rfl

theorem liveLevel (small : Cursor.wide b.limit = false) :
    (livePage b).level = (guard b).level.setWidth 8 := by
  rw [← liveTag small]
  simp [DirectMap.Page.tag]

def enteredPC (b : BootConfig) := DirectMap.Enter.targetFor (livePage b) (width b)

structure Entered (img : Image) (b : BootConfig) (s t z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  mapping : Mapping img b s t r a x word parent
  post : DirectMap.Enter.CursorPost t z cursorDepth (base b) (descriptorStart b)
    (descriptorEnd b) (width b) (livePage b) (livePage b)
  object : cursor b z.mem (node b r a parent) (guard b)
  supply : Supply img b z.mem a (node b r a parent) word (guard b) (inventory b r a)
  gp : z.regs.get 3 = KA.cpuLocal
  bound : (width b).tag ≤ (livePage b).tag

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
