import M0.Runtime.Kspace.Table.Cached.Archive
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode.ISA
import M0.Runtime.Kspace.Table.Pages.Resume
import M0.Runtime.Kspace.Table.Loop.Complete

/-! An instance of the root-loop supply backed by the real per-CPU
cache. Pending pages are listed in allocation order. The owned child
blocks are kept in reverse order so each successful call adds one
separating conjunction. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}

structure Inventory where
  pool : FreeRAM
  pending : List PAddr
  used : List PAddr
  count : PAddr

def Fresh (b : BootConfig) (root : PAddr) (r : FreeRAM) (a : PAddr) : Prop :=
  a ≠ root ∧ Memset.Region b.ram a 4096 ∧ available r.free a 4096

inductive Take (b : BootConfig) (root : PAddr) : Inventory → PAddr → Inventory → Prop
  | pop {r : FreeRAM} {xs used : List PAddr} {a old : PAddr} (one : Fresh b root r a) (unique : a ∉ xs) (other : root ∉ xs) :
      Take b root ⟨r,a :: xs,used,old⟩ a ⟨r.takeRange a 4096,xs,a :: used,old-4096⟩

structure Ready (img : Image) (b : BootConfig) (inv : Inventory) (m : Memory) : Prop where
  pages : Pages b m inv.pending.reverse inv.count
  ro : ReadOnly img m
  cell : ∃ word, DirectMap.PTE.Encode.ISA m word b.harts

structure Acquired (img : Image) (b : BootConfig) (inv : Inventory) (a : PAddr) (m : Memory) : Prop
    extends Ready img b inv m where
  frame : Slot.Frame b a
  fresh : a ∉ inv.pending

def code := AllocEntry.startRows ++ (Cache.Request.rows ++ AllocEntry.Success.rows)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def children : List PAddr → IProp GF
  | [] => iprop(emp)
  | a :: rest => iprop(block a 4096 (fun _ => 0) ∗ children rest)

def assets (real : BootImage) (inv : Inventory) : IProp GF :=
  iprop(real.pool inv.pool.free ∗ children inv.used)

def supply (y : Pool.Transfer.Pools.View) (img : Image) (b : BootConfig) (root : PAddr) (real : BootImage)
    (history : Refill.History := Refill.History.first b) : Loop.Supply GF Inventory where
  code := code
  assets := assets real
  ready := fun inv m => Ready img b inv m ∧ Reserve b m root y history ∧
    Archive b root y inv.used inv.pending m ∧ ∀ a ∈ inv.pending, Reserve.Away y a
  acquired := fun inv a m => Acquired img b inv a m ∧ Reserve b m root y history ∧
    Reserve.Away y a ∧ Archive b root y inv.used inv.pending m (some a) ∧
    ∀ z ∈ inv.pending, Reserve.Away y z
  take := Take b root

end M0.Runtime.Kspace.Table.Cached
