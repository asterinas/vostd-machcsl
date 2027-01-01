import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk.Proof

/-! The first descent and every subsequent one share the PTE test,
the saved parent pointer and the branch inside alloc_entry. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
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

variable {va : PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem runAt {f : Bytes} (h : Vacant b s child l va)
    (empty : Table.Enter.selected f (slot (.large l) va) = 0) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Down.comparePC
      iprop(s.own cpu ∗ block child 4096 f) searchRows AllocEntry.allocatePC
      iprop((Attach.tested v child l).own cpu ∗ block child 4096 f) ∧
      Found b s v child l va := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,visit,out⟩ := Down.runAt cpu hc image access h.ready
  have ready : Vacancy.Ready u child entrySP (Check.guardAt (.large l) cursorDepth)
      (slot (.large l) va) :=
    ⟨(out.keeps 2 (by decide)).trans h.stack,out.address,out.guard,out.index,callRoom.frame,
      by rw [out.mem]; exact h.space,out.bound⟩
  obtain ⟨v,path,post⟩ := Vacancy.run (f := f) cpu hc image access ram ready h.mapped
    (by rw [empty]; rfl)
  rw [empty] at post
  have call := indirect p h out post
  have decision := AllocEntry.decision (rsw := rsw) cpu hc image p cov ram call
    (by cases l <;> decide +kernel) rfl
  exact ⟨v,((visit.frame _).append path).append (decision.frame _),u,out,post,call⟩

theorem run (h : Vacant b s child l va) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Down.comparePC
      iprop(s.own cpu ∗ block child 4096 (fun _ => 0)) searchRows AllocEntry.allocatePC
      iprop((Attach.tested v child l).own cpu ∗ block child 4096 (fun _ => 0)) ∧
      Found b s v child l va :=
  runAt cpu hc image p cov ram h (Table.Enter.selectedZero _)

theorem valid (h : Vacant b s child l va) :
    (contract (GF := GF) cpu b s child l va).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨v,path,post⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists v
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
