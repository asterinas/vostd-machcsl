import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.After

/-! A complete iteration across a fresh level-one descriptor table. -/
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

variable {f : Bytes}

def target (c : Chunk) := Loop.targetPCAt .descriptors c.bytes

def stepRows := prepareRows ++ Install.Series.rows

structure Step (img : Image) (b : BootConfig) (s v : State) (a root word : PAddr)
    (inv : Cached.Inventory) (c : Chunk) (k : Nat) : Prop where
  rootKept : v.regs.get 8 = s.regs.get 8
  boundary : Boundary img b v a root word (Attach.spent inv) c.advance (k+1)
  leaf : Cursor.Lock.HeldAt b v.mem (Attach.fresh inv) 1
  count : Word v.mem (Slot.pa b (Attach.fresh inv) 0) 2 (BitVec.ofNat 16 c.count)
  distinct : Attach.fresh inv ∉ (Attach.spent inv).pending.reverse
  keeps : Allocate.KeepsLocks b s.mem v.mem (Attach.fresh inv)

theorem filedStep (alloc : Allocated img b s u a root word inv c k)
    (prev : Waiting b s.mem a root inv) (done : Filed b c u v (Attach.fresh inv) word)
    (p : Plan b) (small : Cursor.wide b.limit = false) (ok : Chunk.Valid b c) :
    Step img b s v a root word inv c k := by
  have ready := Begun.filling alloc.begun alloc.change
  have frame := ready.leaf.held.frame
  refine ⟨done.savedRoot alloc.begun.stable.saved,ready.after done p small ok prev rfl,done.frame.header p frame ready.leaf.held,
    done.after.count,ready.distinct,?_⟩
  intro addr level ne old
  exact done.frame.header p frame (alloc.change.locks ne old)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem step (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Boundary img b s a root word inv c k) (ok : Chunk.Valid b c)
    (credit : 1 ≤ inv.pending.length) (blank : Table.Enter.selected f c.index = 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      iprop(s.own cpu ∗ block root 4096 f ∗ real.pool inv.pool.free)
      stepRows (target c.advance)
      iprop(∃ v : State, ⌜Step img b s v a root word inv c k⌝ ∗ v.own cpu ∗
        block root 4096 (Attach.page inv c.index f) ∗
        block (Attach.fresh inv) 4096 (c.table word) ∗ real.pool (Attach.spent inv).pool.free) := by
  have get := allocate (real := real) (rsw := rsw) cpu hc image p cov ram elf small h ok credit blank
  refine get.bind (own := fun u : State => iprop(u.own cpu ∗
      block root 4096 (Attach.page inv c.index f) ∗
      block (Attach.fresh inv) 4096 (fun _ => 0) ∗ real.pool (Attach.spent inv).pool.free)) ?_
  intro u alloc
  have go := Install.Series.run (rsw := rsw) cpu hc image p cov ram
    ok.request (Begun.prepared alloc.begun ok (h.nextCall ok))
  let q := c.request (Attach.fresh inv) word
  have page : q.table q.steps = c.table word := by
    unfold Install.Series.Request.table Install.Series.Request.target
    rfl
  have addr : q.node = Attach.fresh inv := rfl
  rw [page,addr] at go
  apply (go.frame iprop(block root 4096 (Attach.page inv c.index f) ∗
      real.pool (Attach.spent inv).pool.free)).consequence
  · iintro ⟨Hu,Hparent,Hleaf,Hpool⟩
    iframe Hu Hparent Hleaf Hpool
  iintro ⟨⟨%v,%done,Hv,Hleaf⟩,Hparent,Hpool⟩
  iexists v
  iframe Hv Hleaf Hparent Hpool
  ipureintro
  exact filedStep alloc h.waiting done p small ok


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
