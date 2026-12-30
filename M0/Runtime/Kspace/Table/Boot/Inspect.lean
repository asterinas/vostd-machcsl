import M0.Runtime.Kspace.Table.Boot.Map
import M0.Runtime.Kspace.Table.DirectMap.Initial.Link

/-! Distinguish the first direct-map write request from the
call to the panic formatter. No bound excluding the latter is assumed. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode
open Cursor.Dfs

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def boundaryPC (b : BootConfig) := DirectMap.Branch.target b.limit

def Inspected (img : Image) (b : BootConfig) (v : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) :=
  ∃ s, AtMap img b s r a x ∧ DirectMap.Initial.Post s v a (a+4096) b.limit cursorDepth

theorem AtMap.ready (h : AtMap img b s r a x) (p : Plan b) (cov : Descriptor.covered b) :
    DirectMap.Initial.Ready s b a (a+4096) b.limit cursorDepth (result b r a) := by
  obtain ⟨frame,lookup⟩ := h.lookup p cov
  obtain ⟨_,_,out⟩ := h
  obtain ⟨u,_,post⟩ := out.trace
  exact ⟨DirectMap.Enter.fromInvoke cursorRoom (Cursor.Range.ofPlan p cov) (by decide +kernel)
    post out.object,frame,lookup⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem inspect (h : AtMap img b s r a x) (yes : enough b = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.exitPC
      iprop(s.own cpu ∗ remaining b real r a) DirectMap.Initial.rows (boundaryPC b)
      iprop(∃ t : State, ⌜Inspected img b t r a x⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  obtain ⟨t,path,out⟩ := DirectMap.Initial.run cpu hc image (Tree.access cpu hc b rsw) ram
    (h.ready p cov) real
  rw [remaining,ite_eq_left yes]
  apply path.consequence .rfl
  unfold Cursor.Dfs.Root.owned
  iintro ⟨Ht,Hp,Hc⟩
  iexists t
  iframe Ht Hp Hc
  ipureintro
  exact ⟨s,h,out⟩

end M0.Runtime.Kspace.Table.Boot
