import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Store
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Route

/-! Induction over the physical cache. Each iteration executes the
lookup, allocation, all PTE writes, and the renewed selector. -/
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

def final (b : BootConfig) := last (fuel b) (Chunk.first b)
def history (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  placed (fuel b) (Chunk.first b) (seed b r a)

theorem Eligible.geometry (e : Eligible b) (p : Plan b) (small : Cursor.wide b.limit = false)
    (region : Backed b) (r : FreeRAM) (a : PAddr) : Exact b (final b) (history b r a) :=
  let ok := e.valid p small region
  (Exact.initial ok r a).full ok _

theorem Eligible.why (e : Eligible b) (p : Plan b) (small : Cursor.wide b.limit = false)
    (region : Backed b) (r : FreeRAM) (a : PAddr) :
    let following := (final b).advance
    following.bytes = 0 ∨ (history b r a).inv.pending = [] ∨
      largest following.pa following.va following.bytes ≠ .base :=
  canStop (e.valid p small region) (fuel b) (e.left r a)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)

omit [BootWindow] in
theorem halt (h : Looping img b s a root word hist c) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (target c.advance)
      iprop(s.own cpu ∗ store real root word hist) stepRows (target c.advance)
      iprop(∃ v : State, ⌜Looping img b v a root word hist c⌝ ∗ v.own cpu ∗
        store real root word hist) := by
  have nop := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
    cpu cfg (target c.advance) iprop(s.own cpu ∗ store real root word hist)
  refine Replay.Program.embedTransition ?_ (List.nil_subset _)
  apply nop.consequence .rfl
  iintro H
  iexists s
  iframe H
  ipureintro
  exact h

include hc image p cov ram

theorem run (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Looping img b s a root word hist c) (n : Nat) (credit : hist.inv.pending.length = n) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (target c.advance)
      iprop(s.own cpu ∗ store real root word hist) stepRows (target (last n c).advance)
      iprop(∃ v : State, ⌜Looping img b v a root word (placed n c hist) (last n c)⌝ ∗
        v.own cpu ∗ store real root word (placed n c hist)) := by
  induction n generalizing c hist s with
  | zero => exact halt cpu h
  | succ n ih =>
    simp only [last,placed]
    split
    next go =>
      have enough : 1 ≤ hist.inv.pending.length := by omega
      rw [(Attach.split enough).1,List.length_cons,Nat.succ.injEq] at credit
      have following := nextTable (rsw := rsw) (real := real) cpu hc image p cov ram
        elf small h (h.valid.next go) enough
      have path := following.bind
        (own := fun v : State => iprop(v.own cpu ∗ store real root word (hist.push c.advance)))
        (fun _ out => ih out credit)
      exact Replay.Program.embedTransition path fun _ hit => (List.mem_append.mp hit).elim id id
    exact halt cpu h

theorem extend (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (e : Eligible b) (h : BatchMapped img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (endPC b)
      iprop(t.own cpu ∗ mapped b real r a word parent) stepRows (target (final b).advance)
      iprop(∃ v : State,
        ⌜Looping img b v a (node b r a parent) word (history b r a) (final b)⌝ ∗
        v.own cpu ∗ assets b real r a word parent (history b r a)) := by
  have path := run (rsw := rsw) (real := real) cpu hc image p cov ram
    elf small (e.looping h p small region) (fuel b) (e.left r a)
  rw [endPC,e.bytes]
  apply (path.frame iprop(parents b r a parent ∗ rest b r a word parent)).consequence
  · iintro ⟨Ht,Hmapped⟩
    ihave Hall := e.openTables $$ Hmapped
    unfold assets
    icases Hall with ⟨Hstore,Hrest⟩
    iframe Ht Hstore Hrest
  unfold assets history
  iintro ⟨⟨%v,%out,Hv,Hstore⟩,Hrest⟩
  iexists v
  iframe Hv Hstore Hrest
  ipureintro
  exact out


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
