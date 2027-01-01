import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Destination
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach.Link
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk.Branch
import M0.Runtime.Kspace.Table.DirectMap.Resume.Link

/-! A single vacant slot makes a call to alloc_entry and publishes a
guard. The two possible descents share one callback and one postcondition.
The level test decides whether to repeat the descent or to check a leaf. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory}

abbrev origin := Stack.addr cursorDepth + 48

def depth : Step → Depth
  | .third => .third
  | .second => .second

def target : Step → Page
  | .third => .large .second
  | .second => .base

def nextGuard : Step → Pack.Guard
  | .third => Pack.Guard.atIndex 1
  | .second => Pack.Guard.atIndex 0

def credit : Step → Nat
  | .third => 5
  | .second => 4

/-- One descent works at an arbitrary pair of cursors, with a
nonzero parent count and any remaining cache budget. -/
structure Aim where
  pa : PAddr
  va : PAddr
  page : Page
  count : BitVec 16

def firstAim (b : BootConfig) : Aim :=
  ⟨base b,descriptorStart b,width b,0⟩

def Aim.index (q : Aim) (step : Step) :=
  slot (.large (depth step)) q.va

abbrev index (b : BootConfig) (step : Step) := (firstAim b).index step

def onceRows := Attach.rows ++ DirectMap.Resume.rows
def rows := onceRows ++ (Walk.searchRows ++ onceRows)

structure Gap (m : Memory) (step : Step) : Prop where
  empty : Read imageBank m (origin + step.offset) 8 0
  stale : ∃ w, Read imageBank m (origin + step.offset + 8) 8 w

structure Stable (b : BootConfig) (t : State) (m : Memory) (q : Aim) : Prop where
  saved : DirectMap.Enter.Saved cursorDepth t.regs m
  request : DirectMap.Enter.RequestFor m cursorDepth q.page q.pa
  current : Read imageBank m (origin + 105) 1 (livePage b).level
  start : Read imageBank m (origin + 80) 8 q.va
  range : CursorRange b m

structure Registers (q : Aim) (s : State) : Prop where
  gp : s.regs.get 3 = KA.cpuLocal
  test : Check.ReadyFor s q.page cursorDepth
  arg : s.regs.get 9 = Stack.addr cursorDepth + 208
  max : s.regs.get 23 = 3
  active : s.regs.get 24 = 1

structure Pending (b : BootConfig) (t s : State) (root : PAddr) (step : Step)
    (q : Aim := firstAim b) : Prop where
  regs : Registers q s
  stable : Stable b t s.mem q
  level : Read imageBank s.mem (origin + 104) 1 step.byte
  gap : Gap s.mem step
  lower : step = .third → Gap s.mem .second
  anchor : Anchor b s.mem root
  below : (nextGuard step).index < (DescriptorMap.guard b).index

structure Source (img : Image) (b : BootConfig) (t s : State) (root a child word : PAddr)
    (g : Pack.Guard) (inv : Cached.Inventory) (step : Step)
    (q : Aim := firstAim b) (extra : Nat := credit step - 1) : Prop where
  pending : Pending b t s root step q
  supply : Supply img b s.mem a child word g inv (extra+1) q.count
  level : g.level.setWidth 8 = (depth step).level
  away : root ∉ inv.pending.reverse

structure Call (img : Image) (b : BootConfig) (t v : State) (root a child word : PAddr)
    (inv : Cached.Inventory) (step : Step)
    (q : Aim := firstAim b) (extra : Nat := credit step - 1) : Prop where
  ready : Attach.Ready img b v a child word (depth step) inv (q.index step) q.count
  pending : Pending b t v root step q
  enough : extra+1 ≤ inv.pending.length
  away : root ∉ inv.pending.reverse

structure Finished (img : Image) (b : BootConfig) (t u : State) (root a child word : PAddr)
    (inv : Cached.Inventory) (step : Step)
    (q : Aim := firstAim b) (extra : Nat := credit step - 1) : Prop where
  regs : Registers q u
  stable : Stable b t u.mem q
  supply : Supply img b u.mem a (Attach.fresh inv) word (nextGuard step) (Attach.spent inv) extra 0
  guard : Check.Guard u.mem (Attach.fresh inv) cursorDepth (target step) q.va
  level : Read imageBank u.mem (origin + 104) 1 (target step).level
  current : u.regs.get 11 = (target step).tag
  stack : u.regs.get 2 = entrySP
  space : Borrow.Walk.StackSpace u.mem
  lower : step = .third → Gap u.mem .second
  anchor : Anchor b u.mem root
  parentHeader : Header b u.mem child (depth step).level
  away : root ∉ (Attach.spent inv).pending.reverse
  below : (nextGuard step).index < (DescriptorMap.guard b).index

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (real : BootImage) (img : Image) (b : BootConfig) (t v : State)
    (r : FreeRAM) (a word parent : PAddr) (l : Depth) : Binary.Contract GF where
  entry := AllocEntry.allocatePC
  exitPC := Check.entry
  code := rows
  pre := iprop((Attach.tested v (node b r a parent) l).own cpu ∗
    block (node b r a parent) 4096 (fun _ => 0) ∗ real.pool (inventory b r a).pool.free)
  post := iprop% ∃ u : State, ⌜Destination img b t u r a word parent⌝ ∗
    u.own cpu ∗ tables b real r a parent (fun _ => 0)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
