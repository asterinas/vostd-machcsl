import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Start

/-! Physical ownership during cross-table iteration. Earlier children
are framed across both allocation and installation. -/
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

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def leafPages (word : PAddr) : List (PAddr × Chunk) → IProp GF
  | [] => iprop(emp)
  | (q,c) :: xs => iprop(block q 4096 (c.table word) ∗ leafPages word xs)

def store (real : BootImage) (root word : PAddr) (hist : History) : IProp GF :=
  iprop(block root 4096 hist.table ∗ real.pool hist.inv.pool.free ∗ leafPages word hist.leaves)

def assets (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (hist : History) : IProp GF :=
  iprop(store real (node b r a parent) word hist ∗ parents b r a parent ∗ rest b r a word parent)

theorem Eligible.openTables (e : Eligible b) :
    mapped (GF := GF) b real r a word parent ⊢ assets b real r a word parent (seed b r a) := by
  simp only [mapped,tables,branchPages,ite_eq_right e.ne,e.short,Bool.false_eq_true,ite_false,
    e.dest,e.stock,e.firstTable,e.index,assets,store,seed,History.push,History.start,leafPages]
  iintro ⟨⟨Hleaf,Hpool,Htable,_⟩,Hrest⟩
  iframe Htable Hleaf Hpool Hrest

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem nextTable (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Looping img b s a root word hist c) (go : Chunk.Valid b c.advance)
    (credit : 1 ≤ hist.inv.pending.length) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (target c.advance)
      iprop(s.own cpu ∗ store real root word hist) stepRows (target c.advance.advance)
      iprop(∃ v : State, ⌜Looping img b v a root word (hist.push c.advance) c.advance⌝ ∗
        v.own cpu ∗ store real root word (hist.push c.advance)) := by
  have pc : target c.advance = KA.cursorMap := by
    rw [target,Loop.targetPCAt,ite_eq_right go.positive]; rfl
  rw [pc]
  have take := step (real := real) (rsw := rsw) cpu hc image p cov ram elf small h.head
    go credit (h.empty go)
  unfold store
  apply (take.frame (leafPages word hist.leaves)).consequence
  · iintro ⟨Hs,Htable,Hpool,Hleaves⟩
    iframe Hs Htable Hpool Hleaves
  simp only [History.push,leafPages]
  iintro ⟨⟨%v,%out,Hv,Htop,Hleaf,Hpool⟩,Hleaves⟩
  iexists v
  iframe Hv Htop Hleaf Hpool Hleaves
  ipureintro
  exact h.continueAt go credit out


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
