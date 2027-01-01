import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Kernel
import M0.Runtime.Kspace.Table.Cursor.Entry
import M0.Runtime.Kspace.Table.Cursor.Child.Link
import M0.Runtime.Kspace.Table.Cursor.New.Link
import M0.Runtime.Kspace.Table.Cursor.Lock.Link

/-! The kernel's mapped interval fits inside one level-three slot.
The constructor examines a single root PTE and then the empty child. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}

abbrev Called (s t : State) :=
  DescriptorMap.Regions.Called s t cursorDepth KA.linked.physBase kernelLength KA.linked.offset

def stop := KA.kernelBase + kernelLength
def rows := (Cursor.New.rows ++ Cursor.Find.rows) ++ Cursor.Child.probeRows

abbrev Request (t : State) (a : PAddr) :=
  Cursor.New.Request t a cursorDepth DescriptorMap.Regions.location 1 KA.kernelBase stop

abbrev Lookup (t u : State) (a : PAddr) :=
  Cursor.New.LookupState t u a cursorDepth DescriptorMap.Regions.location 1 KA.kernelBase stop

structure Probed (t z : State) (a child : PAddr) (f : Bytes) : Prop where
  request : Request t a
  trace : ∃ u, Lookup t u a ∧
    Cursor.Child.Probed (Cursor.Find.found u a child 511 f) z KA.kernelBase true

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (t : State) (a child : PAddr) (f : Bytes) : Binary.Contract GF where
  entry := KA.cursorNew
  exitPC := Cursor.Child.takePC
  code := rows
  pre := iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0))
  post := iprop(∃ z : State, ⌜Probed t z a child f⌝ ∗ z.own cpu ∗
    block a 4096 f ∗ block child 4096 (fun _ => 0))

end M0.Runtime.Kspace.Table.Boot.KernelMap
