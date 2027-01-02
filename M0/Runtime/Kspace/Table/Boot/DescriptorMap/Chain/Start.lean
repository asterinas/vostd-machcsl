import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Initial
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.History

/-! The first descent seeds exactly one child. Each later descent
extends the same contiguous prefix by one parent entry. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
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

open Install.Series (Span)
open Install.Leaf (cursorBase)
open PadIntegral (Read)
variable {root addr : PAddr} {m o : Memory} {j k : Nat}

variable {c : Chunk}

variable {hist : History}

def seed (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (History.start (inventory b r a)).push (Chunk.first b)

theorem Eligible.enough (e : Eligible b) (r : FreeRAM) (a : PAddr) :
    1 ≤ (inventory b r a).pending.length := by
  rw [e.capacity]
  omega

theorem Eligible.left (e : Eligible b) (r : FreeRAM) (a : PAddr) :
    (seed b r a).inv.pending.length = fuel b := by
  have eq := e.capacity r a
  rw [(Attach.split (e.enough r a)).1,List.length_cons,Nat.succ.injEq] at eq
  exact eq

theorem Eligible.looping (e : Eligible b) (h : BatchMapped img b s v r a x word parent)
    (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    Looping img b v a (node b r a parent) word (seed b r a) (Chunk.first b) := by
  obtain ⟨_,mapping,out⟩ := h.trace
  obtain ⟨u,dest,done⟩ := out.trace
  have ready := e.filling dest
  have run := e.result done
  have first := e.valid p small region
  have leaf := run.frame.header p ready.leaf.held.frame ready.leaf.held
  refine ⟨first,(done.savedRoot dest.saved).trans mapping.request.root,
    ready.after run p small first mapping.request.supply.waiting rfl,
    ?_,run.after.count⟩
  exact (History.empty (inventory b r a) b v.mem).push (e.enough r a) leaf ready.distinct
    (fun _ _ _ _ _ lock => lock)

theorem Looping.continueAt (h : Looping img b s a root word hist c)
    (go : Chunk.Valid b c.advance) (credit : 1 ≤ hist.inv.pending.length)
    (out : Step img b s v a root word hist.inv c.advance hist.size) :
    Looping img b v a root word (hist.push c.advance) c.advance := by
  have prior := h.pages
  rw [← (h.valid.climb go.positive).1] at prior
  exact ⟨go,out.rootKept.trans h.rootValue,out.boundary,prior.push credit out.leaf out.distinct
    (fun _ _ _ _ ne held => out.keeps ne held),out.count⟩

theorem Looping.empty (h : Looping img b s a root word hist c) (go : Chunk.Valid b c.advance) :
    Table.Enter.selected hist.table c.advance.index = 0 :=
  h.pages.vacant _ (Nat.le_of_eq (h.valid.climb go.positive).1.symm)


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
