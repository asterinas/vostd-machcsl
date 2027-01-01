import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Run
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Finish
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Link

/-! Recover the destructor's exact scan interval from the final
child. The last leaf need not end on a 2 MiB boundary. -/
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

open Cursor.Dfs.Start (Slice)

private theorem round {addr bytes count finish : Nat}
    (base : 0xffffe00000000000 ≤ addr) (high : finish ≤ 0xffffe00040000000)
    (limit : finish = addr + bytes) (aligned : addr % 4096 = 0)
    (size : count * 4096 = bytes) (pos : 0 < count)
    (bound : addr / 4096 % 512 + count ≤ 512) :
    (finish - 0xffffe00000000000) / 2097152 +
      (if (finish - 0xffffe00000000000) % 2097152 = 0 then 0 else 1) =
      addr / 2097152 % 512 + 1 := by
  split <;> omega

theorem Chunk.Valid.scanEnd (ok : Chunk.Valid b c) (p : Plan b) (small : Cursor.wide b.limit = false)
    (done : c.advance.bytes = 0) : (Drop.scan b .second).stop = c.index + 1 := by
  have endAt := ok.limitNat
  have len := ok.addrs.2.2
  rw [done] at len
  change 0 + c.count * 4096 = c.bytes.toNat at len
  rw [Nat.zero_add] at len
  have start := ok.low
  have top := ok.bound
  have align := ok.span.range.target
  have pos := ok.progress.1
  have bound : c.start + c.count ≤ 512 :=
    (Install.Series.extent (i := c.count) (va := c.va) (l := .base) (n := c.bytes)
      (Nat.le_refl _)).2
  change c.va.toNat / 4096 % 512 + c.count ≤ 512 at bound
  rw [Slice.stop,Slice.full,Slice.extra,(Drop.offsets p small .second).2]
  change _ / 2097152 + (if _ % 2097152 = 0 then 0 else 1) = c.va.toNat / 2097152 % 512 + 1
  exact round start top endAt align len pos bound

theorem Looping.children (h : Looping img b s a root word hist c)
    (p : Plan b) (small : Cursor.wide b.limit = false) (done : c.advance.bytes = 0)
    (drop : Drop.Post b s t root) :
    Release.Branch.Many.Children b t.mem (Drop.scan b .second) (hist.allows root) hist.table := by
  intro j lo hi
  rw [Drop.first p small (by intro bad; cases bad)] at lo
  rw [h.valid.scanEnd p small done] at hi
  obtain ⟨q,part,mem,_,atQ,lock,away⟩ := h.pages.written j lo hi
  exact ⟨q,.inr ⟨away,part,mem⟩,atQ,fitsFrame lock.frame small,Drop.afterDrop drop p lock⟩

def Unlocked (b : BootConfig) (m : Memory) (root : PAddr) (hist : History) : Prop :=
  Word m (Unlock.flag b root) 1 0 ∧
    ∀ j, (Drop.scan b .second).first ≤ j → j < (Drop.scan b .second).stop →
      ∃ q, hist.allows root q ∧ Table.Enter.selected hist.table j = Borrow.Encode.encoded q 0 ∧
        Word m (Unlock.flag b q) 1 0

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem release (small : Cursor.wide b.limit = false)
    (h : Looping img b s a root word hist c) (done : c.advance.bytes = 0)
    (drop : Drop.Post b s t root) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ block root 4096 hist.table) Release.Branch.program Drop.returnPC
      iprop(z.own cpu ∗ block root 4096 hist.table) ∧
      Release.Branch.Returned b t z root cursorDepth (hist.allows root) ∧
      Unlocked b z.mem root hist := by
  have top := h.head.anchor.original
  have enter := Drop.ready drop p small top.held h.valid.locked
  obtain ⟨z,path,ret,cleared⟩ := Release.Branch.Many.runAll (rsw := rsw) cpu hc image p cov ram
    (allow := hist.allows root) (.inl rfl) enter top.mapped (Drop.flag (Drop.afterDrop drop p top.held))
    (by decide +kernel) (h.children p small done drop)
  rw [Drop.releasedAt drop] at path
  exact ⟨z,path,ret,ret.unlocked,cleared⟩


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
