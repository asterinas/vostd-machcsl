import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Acquired
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.First

/-! The actual descriptor interval selects one of three guarded
tables. Keep the optional intermediate table and the original parent
separate from the selected page so future writes can be framed. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

def guard (b : BootConfig) :=
  if lower b then Allocate.choice b else Pack.directGuard b.limit

def node (b : BootConfig) (r : FreeRAM) (a parent : PAddr) :=
  if lower b then Allocate.guardPage b r a else parent

def inventory (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  if lower b then Allocate.inventory b r a else reserve b r a

def acquireRows := publishRows ++ Allocate.finishRows
def openRows := probeRows ++ acquireRows
def rows := openRows ++ firstRows

abbrev Opened (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) :=
  Published img b s z r a x word (node b r a parent) (guard b) (inventory b r a)

structure Mapping (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) (parent : PAddr) : Prop where
  probe : ∃ t, Probed img b s t r a x word ∧ t.regs.get 9 = parent
  request : Request img b z a (node b r a parent) word (guard b) (inventory b r a)

theorem more : ((Cursor.Child.rows ++ Allocate.rows) ++
    (Allocate.finishRows ++ Cursor.New.Locked.rows)) ⊆ acquireRows := by
  intro row hit
  simp only [acquireRows,publishRows,scanRows,Allocate.finishRows,Cursor.New.Locked.rows,
    Cursor.New.Locked.setupRows,Cursor.Lock.rows,Cursor.Lock.suffixRows,Cursor.Lock.fieldRows,
    Early.code,List.map_append,List.mem_append] at hit ⊢
  grind only

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def parents (b : BootConfig) (r : FreeRAM) (a parent : PAddr) : IProp GF :=
  if lower b then
    iprop(block parent 4096 (Allocate.page b r a) ∗
      if Allocate.deeper b then block (Allocate.child b r a) 4096 (Allocate.innerPage b r a)
      else emp)
  else emp

def reserved (b : BootConfig) (real : BootImage) (r : FreeRAM) (a parent : PAddr) : IProp GF :=
  iprop(block (node b r a parent) 4096 (fun _ => 0) ∗ real.pool (inventory b r a).pool.free ∗
    parents b r a parent)

def owned (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  iprop(reserved b real r a parent ∗ rest b r a word parent)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
