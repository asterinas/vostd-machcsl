import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Fill
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Finish

/-! Transfer the idle-page and physical cache resources through the
whole destructor, including every nested unlock store. -/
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

variable {n m o : Memory} {addr q fresh : PAddr} {j k : Nat} {xs : List PAddr}

structure Carry (img : Image) (b : BootConfig) (m : Memory) (a word : PAddr)
    (inv : Cached.Inventory) : Prop where
  stock : Stock img b m inv.pending.reverse inv.count word a
  usable : Cached.Usable b a inv
  waiting : ∃ previous, Waiting b m a previous inv

theorem Carry.stack (h : Carry img b m a word inv) (p : Plan b) (edit : Writes m n addr k)
    (high : addr.toNat + k ≤ initStackPA.toNat + initStackSize)
    (gap : apart addr k (physical (Stack.addr cursorDepth)) 8 := by decide +kernel) :
    Carry img b n a word inv := by
  obtain ⟨parent,idle⟩ := h.waiting
  exact ⟨h.stock.stack p edit (Nat.le_trans high (by decide +kernel)),h.usable,
    parent,idle.stack p edit high gap⟩

theorem Carry.root (h : Carry img b m a word inv) : TableRoot m a := by
  obtain ⟨_,idle⟩ := h.waiting
  exact idle.root

variable {active : PAddr → Prop}

theorem Drop.Cleaned.carry (h : Drop.Cleaned b s v child active) (p : Plan b)
    (prev : Carry img b s.mem a word inv)
    (away : ∀ q, active q → q ∉ inv.pending.reverse) :
    Carry img b v.mem a word inv := by
  obtain ⟨t,u,drop,back,test⟩ := h.trace
  rw [test.mem]
  obtain ⟨_,one,two⟩ := drop.edits
  have prior := (prev.stack p one (by decide +kernel)).stack p two (by decide +kernel)
  obtain ⟨q,idle⟩ := prior.waiting
  have root := back.edits.keep p idle.root (by decide +kernel) (by decide +kernel)
  exact ⟨preserveStock back.edits p away prior.stock,prior.usable,q,
    idle.same root (fun _ page => preserveIdle back.edits p page)⟩

theorem Destination.carry (ready : Destination img b t u r a word parent)
    (p : Plan b) (done : Filled b u v r a word parent) :
    Carry img b v.mem a word (balance b r a) :=
  ⟨done.frame.edits.stock p ready.input.frame ready.away ready.stock,ready.usable,
    _,ready.waiting.usingPage p ready.input.frame rfl done.frame⟩


end M0.Runtime.Kspace.Table.Boot.DescriptorMap
