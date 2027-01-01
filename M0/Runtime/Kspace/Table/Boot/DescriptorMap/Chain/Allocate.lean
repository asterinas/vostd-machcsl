import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Enter
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Proof

/-! The real vacancy probe runs against the current nonempty table.
Only the selected PTE must be vacant. At return the parent count
has advanced and the new, locked table is still blank. -/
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

def prepareRows := (DirectMap.Enter.rows ++ Walk.belowRows) ++ Descend.onceRows

structure Allocated (img : Image) (b : BootConfig) (s u : State) (a root word : PAddr)
    (inv : Cached.Inventory) (c : Chunk) (k : Nat) : Prop where
  begun : Begun img b s u a root word inv c k
  change : Descend.Change b s u root inv (BitVec.ofNat 16 k)

theorem allocated (p : Plan b) (enter : Inside s t b c)
    (found : Walk.Found b (Walk.initial t) v root .second c.va)
    (ready : Begun img b s u a root word inv c k)
    (effect : Descend.Change b v u root inv (BitVec.ofNat 16 k)) :
    Allocated img b s u a root word inv c k := by
  refine ⟨ready,effect.count,?_⟩
  intro q rank distinct old
  exact effect.locks distinct ((old.keep p enter.writes (by decide +kernel)).keep p
    found.writes (by decide +kernel))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem allocate (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Boundary img b s a root word inv c k) (ok : Chunk.Valid b c)
    (credit : 1 ≤ inv.pending.length) (blank : Table.Enter.selected f c.index = 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      iprop(s.own cpu ∗ block root 4096 f ∗ real.pool inv.pool.free)
      prepareRows Check.entry
      iprop(∃ u : State, ⌜Allocated img b s u a root word inv c k⌝ ∗ u.own cpu ∗
        block root 4096 (Attach.page inv c.index f) ∗
        block (Attach.fresh inv) 4096 (fun _ => 0) ∗ real.pool (Attach.spent inv).pool.free) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨t,enter,post⟩ := DirectMap.Enter.runCursor cpu hc image access (h.enter ok)
  have pc : DirectMap.Enter.targetFor (.large .second) .base = Down.entry := by decide +kernel
  rw [pc] at enter
  have inside : Inside s t b c := post
  have range := inside.range h.range
  have prep := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (Down.initRunFor post.cursor range.token range.location)
  obtain ⟨v,visit,found⟩ := Walk.runAt (rsw := rsw) cpu hc image p cov ram
    (inside.vacant h p small ok credit) blank
  have call := (inside.source h p small ok credit).call p found
  have issued := Descend.publish (rsw := rsw) (real := real) cpu hc image p cov ram elf call f
  have eq : Resume.exitPC .second (c.aim k).page.tag = Check.entry := by
    change Resume.exitPC .second Page.base.tag = Check.entry
    decide +kernel
  rw [eq,show (c.aim k).index .second = c.index by rfl,show Descend.depth .second = .second by rfl] at issued
  have prefixPath := ((enter.frame _).append ((prep.frame _).append visit)).frame (real.pool inv.pool.free)
  refine Binary.path.append ?_ (issued.consequence .rfl ?_)
  · apply prefixPath.consequence _ _
    · iintro ⟨Hs,Htable,Hpool⟩
      iframe Hs Htable Hpool
    iintro ⟨⟨Hs,Htable⟩,Hpool⟩
    iframe Hs Htable Hpool
  iintro ⟨%u,%out,H⟩
  iexists u
  iframe H
  ipureintro
  exact allocated p inside found out.1 out.2

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
