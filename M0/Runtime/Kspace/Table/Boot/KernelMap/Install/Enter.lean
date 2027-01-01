import M0.Runtime.Kspace.Table.Boot.KernelMap.First
import M0.Runtime.Kspace.Table.DirectMap.Enter.Link
import M0.Runtime.Kspace.Table.DirectMap.Check.Spec
import M0.Runtime.Kspace.Table.Boot.Install.Series.Span

/-! The first kernel page is already at the locked level. The live cursor
and both permission bytes are available before the first leaf check. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)
open DirectMap
open Linear Linear.Fill

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u : State} {a word : PAddr} {img : Image} {inv : Cached.Inventory}

abbrev Entered (s t : State) :=
  DirectMap.Enter.CursorPost s t cursorDepth KA.linked.physBase KA.kernelBase stop
    .base .base .base true

theorem Mapping.input (h : Mapping img b s a word inv) :
    DirectMap.Enter.CursorInput s cursorDepth KA.linked.physBase KA.kernelBase stop
      .base .base .base true := by
  obtain ⟨_,_,out⟩ := h.sent
  exact ⟨cursorRoom,by decide +kernel,out.space,out.stack,out.cursor,out.arg,
    ⟨out.present,out.level,out.flags,out.kind,out.address⟩,
    ⟨h.object.start,h.object.stop,h.object.level,h.object.current⟩,
    by decide +kernel,by decide +kernel,Nat.le_refl _⟩

theorem Mapping.retain (h : Mapping img b s a word inv) (p : Plan b) (out : Entered s t) :
    Live img b t.mem a word inv :=
  h.toLive.keep p out.writes (by decide +kernel) (.inl (by decide +kernel))

theorem Live.guardAt {m : Memory} (h : Live img b m a word inv) :
    Check.Guard m (leaf inv) cursorDepth .base KA.kernelBase :=
  ⟨h.object.tags 0 (by decide),h.object.guard,h.object.start⟩

theorem span : Install.Series.Span .base KA.linked.physBase KA.kernelBase kernelLength :=
  ⟨by constructor <;> decide +kernel,fits,width⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram)
include hc image

theorem enterLeaf (h : Mapping img b s a word inv) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      (s.own cpu) DirectMap.Enter.rows Check.entry (t.own cpu) ∧ Entered s t := by
  obtain ⟨t,path,out⟩ := DirectMap.Enter.runCursor cpu hc image (Tree.access cpu hc b rsw) h.input
  rw [DirectMap.Enter.targetFor_same] at path
  exact ⟨t,path,out⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
