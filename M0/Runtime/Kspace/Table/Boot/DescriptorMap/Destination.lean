import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Retain
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Place
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach.Spec

/-! The entry slot and the allocator inventory after zero, one or
two descents. Every installed subtree remains owned separately from
the page that receives the leaf. -/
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

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

def double (b : BootConfig) := decide ((livePage b).tag = 3 ∧ (width b).tag = 1)

def destination (b : BootConfig) (r : FreeRAM) (a parent : PAddr) : PAddr :=
  let inv := inventory b r a
  if (width b).tag = (livePage b).tag then node b r a parent
  else if double b then Attach.fresh (Attach.spent inv) else Attach.fresh inv

def balance (b : BootConfig) (r : FreeRAM) (a : PAddr) : Cached.Inventory :=
  let inv := inventory b r a
  if (width b).tag = (livePage b).tag then inv
  else if double b then Attach.spent (Attach.spent inv) else Attach.spent inv

/-- Stack fields shared by all levels of the same cursor. -/
structure CursorRange (b : BootConfig) (m : Memory) : Prop where
  token : PadIntegral.Read imageBank m (Stack.addr cursorDepth + 48 + 64) 8 (Stack.addr cursorDepth + 327)
  location : PadIntegral.Read imageBank m (Stack.addr cursorDepth + 48 + 72) 8 DirectMap.Next.location
  position : PadIntegral.Read imageBank m (Stack.addr cursorDepth + 48 + 88) 8 (descriptorStart b)
  stop : PadIntegral.Read imageBank m (Stack.addr cursorDepth + 48 + 96) 8 (descriptorEnd b)

theorem CursorRange.ofObject {m : Memory} (obj : cursor b m child g) : CursorRange b m :=
  ⟨obj.token,obj.location,obj.position,obj.stop⟩

structure Destination (img : Image) (b : BootConfig) (t u : State) (r : FreeRAM)
    (a word parent : PAddr) : Prop where
  input : ReadyToWrite b u (destination b r a parent) word
  saved : DirectMap.Enter.Saved cursorDepth t.regs u.mem
  current : PadIntegral.Read imageBank u.mem (Stack.addr cursorDepth + 48 + 105) 1 (livePage b).level
  range : CursorRange b u.mem
  gp : u.regs.get 3 = KA.cpuLocal
  held : Cursor.Lock.HeldAt b u.mem (destination b r a parent) (width b).level
  stock : Stock img b u.mem (balance b r a).pending.reverse (balance b r a).count word a
  usable : Cached.Usable b a (balance b r a)
  away : destination b r a parent ∉ (balance b r a).pending.reverse
  enough : 3 ≤ (balance b r a).pending.length
  anchor : Anchor b u.mem (node b r a parent)
  middle : double b = true → Header b u.mem (Attach.fresh (inventory b r a)) 2
  waiting : Waiting b u.mem a (destination b r a parent) (balance b r a)
  parentAway : node b r a parent ∉ (balance b r a).pending.reverse
  parentCount : (width b).tag ≠ (livePage b).tag → double b = false →
    Word u.mem (Slot.pa b (node b r a parent) 0) 2 1

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def branchPages (b : BootConfig) (r : FreeRAM) (a parent : PAddr) : IProp GF :=
  let inv := inventory b r a
  if (width b).tag = (livePage b).tag then emp
  else
    iprop(block (node b r a parent) 4096 (Attach.page inv (vpn b)) ∗
      if double b then
        block (Attach.fresh inv) 4096
          (Attach.page (Attach.spent inv) (slot (.large .second) (descriptorStart b)))
      else emp)

def tables (b : BootConfig) (real : BootImage) (r : FreeRAM) (a parent : PAddr) (f : Bytes) : IProp GF :=
  iprop(block (destination b r a parent) 4096 f ∗ real.pool (balance b r a).pool.free ∗
    branchPages b r a parent)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
