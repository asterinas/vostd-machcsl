import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Index
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach.Spec
import M0.Runtime.Kspace.Table.DirectMap.Down.Link
import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Link

/-! Proofs for the first use of an empty locked node. A matching
level goes to replacement. Otherwise a zero PTE must trigger the
allocation arm with a pointer to the active guard. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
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

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

structure Vacant (b : BootConfig) (s : State) (child : PAddr) (l : Depth) (va : PAddr) : Prop where
  ready : Down.ReadyAt s child cursorDepth l va (slot (.large l) va)
  stack : s.regs.get 2 = entrySP
  frame : Slot.Frame b child
  level : Word s.mem (Slot.pa b child 0 + 3) 1 l.level
  mapped : Memset.Region b.ram child 4096
  space : Walk.StackSpace s.mem

structure Found (b : BootConfig) (s v : State) (child : PAddr) (l : Depth) (va : PAddr) : Prop where
  trace : ∃ u, Down.PostAt s u child cursorDepth l (slot (.large l) va) ∧
    Vacancy.Post u v entrySP (Check.guardAt (.large l) cursorDepth) (slot (.large l) va) 0 ∧
    AllocEntry.Indirect b v child callDepth entrySP (Attach.refPtr l) 0 l.level

def searchRows := (Down.compareRows ++ Vacancy.rows) ++ AllocEntry.decisionRows

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (child : PAddr) (l : Depth) (va : PAddr) :
    Binary.Contract GF where
  entry := Down.comparePC
  exitPC := AllocEntry.allocatePC
  code := searchRows
  pre := iprop% s.own cpu ∗ block child 4096 (fun _ => 0)
  post := iprop% ∃ v : State, ⌜Found b s v child l va⌝ ∗
    (Attach.tested v child l).own cpu ∗ block child 4096 (fun _ => 0)

def belowRows := code Down.init ++ searchRows

abbrev initial (z : State) := Down.initialAt z cursorDepth DirectMap.Next.location

structure Below (img : Image) (b : BootConfig) (s t z v : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word parent : PAddr) (l : Depth) : Prop where
  entered : Entered img b s t z r a x word parent
  current : livePage b = .large l
  less : (width b).tag < l.tag
  found : Found b (initial z) v (node b r a parent) l (descriptorStart b)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
