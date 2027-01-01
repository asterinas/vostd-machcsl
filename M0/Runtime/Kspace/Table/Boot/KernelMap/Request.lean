import M0.Runtime.Kspace.Table.Boot.KernelMap.Link
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Carry
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Node

/-! Acquire the level-three guard, validate the empty slot and dispatch
the first allocation for the kernel interval. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}
open DescriptorMap
open DescriptorMap.Regions (location)
open Linear Linear.Fill

theorem Probed.interval (h : Probed t z a child f) :
    Allocate.Interval z 1 KA.kernelBase stop := by
  obtain ⟨u,lookup,out⟩ := h.trace
  have keep := Cursor.Find.kept u a child 511 f
  exact ⟨(out.kept 19 (by decide)).trans ((keep 19 (by decide)).trans lookup.start),
    (out.kept 24 (by decide)).trans ((keep 24 (by decide)).trans lookup.last),
    (out.kept 21 (by decide)).trans ((keep 21 (by decide)).trans lookup.order),.inl rfl,
    (out.kept 26 (by decide)).trans ((keep 26 (by decide)).trans lookup.base)⟩

def Requested (b : BootConfig) (z u : State) (child : PAddr) : Prop :=
  ∃ y, Cursor.Child.Requested b z u child b.limit y cursorDepth location KA.kernelBase stop 510

structure AtAllocate (b : BootConfig) (t u : State) (a child : PAddr) (f : Bytes) : Prop where
  trace : ∃ z, Probed t z a child f ∧ Requested b z u child

def requestRows := rows ++ Cursor.Child.rows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem requestChild (h : Probed t z a child f) (small : Cursor.wide b.limit = false)
    (node : Cursor.Node b z.mem child 3) (count : Word z.mem (Slot.pa b child 0) 2 0)
    (mapped : Memset.Region b.ram child 4096) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.takePC
      iprop(z.own cpu ∗ block child 4096 (fun _ => 0)) Cursor.Child.rows AllocEntry.allocatePC
      iprop(u.own cpu ∗ block child 4096 (fun _ => 0)) ∧ Requested b z u child := by
  obtain ⟨y,ready⟩ := h.prepare small node
  have missing : Cursor.Child.Missing b z child b.limit y cursorDepth location KA.kernelBase stop 510 :=
    ⟨ready,h.missing.2.1,by decide,h.missing.2.2,count⟩
  obtain ⟨u,path,out⟩ := Cursor.Child.request (rsw := rsw) cpu hc image p cov ram
    missing (by decide +kernel) mapped
  exact ⟨u,path,y,out⟩

theorem enter (h : Called s t)
    (root : Word t.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0))
    (aligned : a.toNat % 4096 = 0) (lookup : Cursor.Find.Lookup b.ram a child f 511)
    (small : Cursor.wide b.limit = false) (idle : IdleChild b t.mem child) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorNew
      iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0))
      requestRows AllocEntry.allocatePC
      iprop(∃ u : State, ⌜AtAllocate b t u a child f⌝ ∗ u.own cpu ∗
        block a 4096 f ∗ block child 4096 (fun _ => 0)) := by
  obtain ⟨z,first,out⟩ := run cpu hc image (Tree.access cpu hc b rsw) ram h root aligned lookup idle.mapped
  have live : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorNew
      iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0))
      rows Cursor.Child.takePC
      iprop(∃ z : State, ⌜Probed t z a child f ∧ Cursor.Node b z.mem child 3 ∧
        Word z.mem (Slot.pa b child 0) 2 0⌝ ∗ z.own cpu ∗
        block a 4096 f ∗ block child 4096 (fun _ => 0)) := by
    apply first.consequence .rfl
    unfold State.own
    iintro ⟨⟨Hr,Hm⟩,Hp⟩
    ihave %page := idleNode (GF := GF) (idle.below p out.writes) p $$ Hm
    iexists z
    iframe Hr Hm Hp
    ipureintro
    exact ⟨out,page⟩
  apply live.bind (own := fun z : State => iprop(z.own cpu ∗ block a 4096 f ∗
    block child 4096 (fun _ => 0)))
  intro v facts
  obtain ⟨u,path,done⟩ := requestChild (rsw := rsw) cpu hc image p cov ram facts.1 small
    facts.2.1 facts.2.2 idle.mapped
  apply (path.frame (block a 4096 f)).consequence
  · iintro ⟨Hv,Hroot,Hchild⟩
    iframe Hv Hchild Hroot
  iintro ⟨⟨Hu,Hchild⟩,Hroot⟩
  iexists u
  iframe Hu Hroot Hchild
  ipureintro
  exact ⟨v,facts.1,done⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
