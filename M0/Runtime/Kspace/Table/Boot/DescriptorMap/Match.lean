import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Destination

/-! The caller already owns the target when guard and requested leaf
have the same level. No further allocator call occurs in this case. -/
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

theorem Entered.destination (h : Entered img b s t z r a x word parent)
    (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (eq : (width b).tag = (livePage b).tag) :
    Destination img b t z r a word parent := by
  have held := h.supply.held
  rw [← liveLevel small,← Page.tag_injective eq] at held
  constructor <;> try simp only [DescriptorMap.destination,balance,eq,ite_true]
  · exact h.readyToWrite p small region (Page.tag_injective eq)
  · exact h.post.saved
  · exact h.post.fields.current
  · exact CursorRange.ofObject h.object
  · exact h.gp
  · exact held
  · exact h.supply.stock
  · exact h.supply.usable
  · exact h.supply.away
  · exact h.supply.enough
  · exact liveHeader h small
  · intro impossible
    obtain ⟨top,base⟩ := of_decide_eq_true impossible
    rw [eq,top] at base
    contradiction
  · exact h.supply.waiting
  · exact h.supply.away
  · simp

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def initialTables (b : BootConfig) (real : BootImage) (r : FreeRAM) (a parent : PAddr) : IProp GF :=
  iprop(block (node b r a parent) 4096 (fun _ => 0) ∗ real.pool (inventory b r a).pool.free)

theorem initialTables.same (eq : (width b).tag = (livePage b).tag) :
    initialTables (GF := GF) b real r a parent ⊢ tables b real r a parent (fun _ => 0) := by
  simp only [initialTables,tables,destination,balance,branchPages,eq,ite_true]
  iintro ⟨Hp,Hpool⟩
  iframe Hp Hpool

omit [Board] [CurCtx] in
theorem samePC (eq : (width b).tag = (livePage b).tag) :
    enteredPC b = Check.entry := by
  rw [enteredPC,DirectMap.Enter.targetFor,ite_eq_left eq]
  rfl

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
