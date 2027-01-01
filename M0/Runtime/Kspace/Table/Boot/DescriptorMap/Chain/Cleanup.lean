import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Scan

/-! At the end of a multi-table run, execute the cursor destructor,
unlock every child and check all four guard tags. -/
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

structure Cleared (b : BootConfig) (s v : State) (root : PAddr) (hist : History) : Prop where
  clean : Drop.Cleaned b s v root (hist.allows root)
  locks : Unlocked b v.mem root hist

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem cleanup (small : Cursor.wide b.limit = false)
    (h : Looping img b s a (node b r a parent) word hist c) (done : c.advance.bytes = 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Drop.entry
        iprop(s.own cpu ∗ assets b real r a word parent hist) Drop.cleanupRows Drop.nextPC
        iprop(z.own cpu ∗ assets b real r a word parent hist) ∧
      Cleared b s z (node b r a parent) hist := by
  obtain ⟨t,call,drop⟩ := Drop.run cpu hc image (Tree.access cpu hc b rsw) (h.head.done done)
  obtain ⟨v,path,ret,clear⟩ := release (rsw := rsw) cpu hc image p cov ram small h done drop
  have test := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (Drop.check drop p ret)
  have out := Empty.post v
  have body : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ assets b real r a word parent hist) Release.Branch.program Drop.returnPC
      iprop(v.own cpu ∗ assets b real r a word parent hist) := by
    unfold assets store
    apply (path.frame iprop((real.pool hist.inv.pool.free ∗ leafPages word hist.leaves) ∗
      parents b r a parent ∗ rest b r a word parent)).consequence
    · iintro ⟨Ht,⟨Hroot,Hrest⟩,Houter⟩
      iframe Ht Hroot Hrest Houter
    iintro ⟨⟨Hv,Hroot⟩,Hrest,Houter⟩
    iframe Hv Hroot Hrest Houter
  exact ⟨_,((call.frame _).append body).append (test.frame _),⟨t,v,drop,ret,out⟩,
    by rw [out.mem]; exact clear⟩


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
