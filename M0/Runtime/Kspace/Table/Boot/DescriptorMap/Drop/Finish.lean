import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Release
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Guards
import M0.Runtime.Kspace.Table.DirectMap.Empty.Link

/-! Connect the exhausted iterator to cursor destruction and recursive
unlock. All four conditional unlocks after the call skip their stores. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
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

def cleanupRows := (rows ++ Release.Branch.program) ++ code checks

variable {active : PAddr → Prop}

structure Cleaned (b : BootConfig) (s v : State) (child : PAddr) (active : PAddr → Prop) : Prop where
  trace : ∃ t u, Post b s t child ∧
    Release.Branch.Returned b t u child cursorDepth active ∧
      Empty.Post u v

theorem Cleaned.root (h : Cleaned b s v child active) : v.regs.get 8 = s.regs.get 8 := by
  obtain ⟨_,_,drop,back,test⟩ := h.trace
  exact (test.keeps 8 (by decide)).trans ((back.regs 8 (by decide)).trans (drop.keeps 8 (by decide)))

theorem Cleaned.facts (h : Cleaned b s v child active) (p : Plan b) :
    v.regs.get 2 = Stack.addr cursorDepth ∧ v.regs.get 3 = s.regs.get 3 ∧
    Word v.mem (Unlock.flag b child) 1 0 ∧
    ∀ i < 4, PadIntegral.Read imageBank v.mem (DirectMap.Drop.tag cursorDepth i) 8 0 := by
  obtain ⟨_,_,drop,back,test⟩ := h.trace
  refine ⟨(test.keeps 2 (by decide)).trans ((back.regs 2 (by decide)).trans drop.stack),
    (test.keeps 3 (by decide)).trans (back.gp.trans (drop.keeps 3 (by decide))),?_⟩
  rw [test.mem]
  exact ⟨back.unlocked,empty drop p back⟩

theorem locks (h : Applied img b t v r a word parent) (p : Plan b)
    (small : Cursor.wide b.limit = false) (region : Backed b) :
    Locks b v.mem r a parent := by
  obtain ⟨anchor,mid⟩ := h.anchor p small region
  obtain ⟨_,dest,_⟩ := h.trace
  exact ⟨anchor.original.held,(h.resources p).1,fun two => (mid two).held,
    anchor.original.mapped,dest.input.region,fun two => (mid two).mapped⟩

theorem check (h : Post b s t child) (p : Plan b)
    (back : Release.Branch.Returned b t u child cursorDepth active) :
    Early.run returnPC u checks imageBank = some (nextPC,Empty.checked u) := by
  have ready : Empty.Ready u cursorDepth :=
    ⟨(back.regs 2 (by decide)).trans h.stack,empty h p back⟩
  exact Empty.executeAt (pc := returnPC) ready (by decide +kernel) (by kernel_rfl)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem cleanup (small : Cursor.wide b.limit = false) (region : Backed b)
    (last : bytesLeft b = 0) (h : Applied img b s v r a word parent) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
        iprop(v.own cpu ∗ mapped b real r a word parent) cleanupRows nextPC
        iprop(z.own cpu ∗ mapped b real r a word parent) ∧
      Cleaned b v z (node b r a parent) (allow b r a parent) := by
  obtain ⟨t,call,out⟩ := run cpu hc image (Tree.access cpu hc b rsw)
    (h.dropReady p small region last)
  obtain ⟨u,path,back⟩ := release (rsw := rsw) (real := real) cpu hc image p cov ram
    small region last out (locks h p small region) word
  have test := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (check out p back)
  exact ⟨_,((call.frame _).append path).append (test.frame _),t,u,out,back,Empty.post u⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
