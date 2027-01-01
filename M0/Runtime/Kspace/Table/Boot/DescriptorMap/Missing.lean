import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Probe
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Stock
import M0.Runtime.Kspace.Table.Cursor.Child.Request

/-! If all requested bytes share one 1 GiB slot and the requested
level is smaller, the empty locked parent needs a new child. The
two available cache entries come from the same root constructor. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

def index (b : BootConfig) := Cursor.Child.slot (descriptorStart b)

theorem Probed.missing (h : Probed img b s t r a x word) (p : Plan b)
    (small : Cursor.wide b.limit = false) (go : lower b = true) :
    ∃ y, Cursor.Child.Missing b t (t.regs.get 9) b.limit y cursorDepth
      DirectMap.Next.location (descriptorStart b) (descriptorEnd b) (index b) := by
  obtain ⟨y,ready⟩ := h.prepare p small h.page.1
  obtain ⟨q,pre,out⟩ := h.trace
  obtain ⟨slot,depth⟩ := out.missing go
  exact ⟨y,ready,slot,Cursor.Child.slotLt _,depth,h.page.2.1⟩

theorem Probed.resources (h : Probed img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Remaining img b t.mem r a word ∧ t.regs.get 3 = KA.cpuLocal ∧
    t.regs.get 9 ∉ (reserve b r a).pending.reverse ∧
      ∃ first second xs, Pair b r a (t.regs.get 9) first second xs := by
  obtain ⟨q,pre,out⟩ := h.trace
  rw [out.mem,out.kept 9 (by decide),out.kept 3 (by decide)]
  refine ⟨pre.stock p cov small,?_,pre.away p cov small,pre.nextPair p cov small⟩
  obtain ⟨w,child,first,_,_,_,rfl⟩ := pre.trace
  obtain ⟨v,done,enter⟩ := first.trace
  obtain ⟨_,call,_⟩ := done.next p small
  exact (Cursor.Find.kept w a child 448 (result b r a).page 3 (by decide)).trans
    ((enter.keeps 3 (by decide)).trans call.gp)

def Requested (b : BootConfig) (t z : State) : Prop :=
  ∃ y, Cursor.Child.Requested b t z (t.regs.get 9) b.limit y cursorDepth
    DirectMap.Next.location (descriptorStart b) (descriptorEnd b) (index b)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem request (small : Cursor.wide b.limit = false) (h : Probed img b s t r a x word)
    (go : lower b = true) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (lockPC b)
      iprop(t.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0)) Cursor.Child.rows AllocEntry.allocatePC
      iprop(z.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0)) ∧ Requested b t z := by
  obtain ⟨y,prepared⟩ := h.missing p small go
  obtain ⟨z,path,out⟩ := Cursor.Child.request (rsw := rsw) cpu hc image p cov ram prepared
    (by decide +kernel) h.page.2.2
  rw [lockPC,go]
  exact ⟨z,path,y,out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
