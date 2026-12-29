import M0.Code.Advance
import M0.Runtime.Metadata.Mark.MetadataPage.Spec
import M0.Runtime.Metadata.Construct.Link

/-! Reload the bounds saved at publication. The stock invariant
proves that the corresponding fresh cells remain available after
marking the DTB, the kernel and any untracked RAM prefix. -/
namespace M0.Runtime.Metadata.Mark.MetadataPage
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools Iris
open FrameMeta (metaSP)
open Cursors (afterMetadata)

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

variable {b : BootConfig} {c : Cursors} {done : List Kind} {n : Nat}
    {r : FreeRAM} {s : State}

theorem prepare (bounds : Track.Bounds (Track.region b) s.mem) (sp : s.regs.get 2 = metaSP) :
    Early.run entry s sites imageBank = some (SegmentKind.metaPage.base,called b s) := by
  have load : Early.run entry s loads imageBank = some (callPC,args b s) := by
    have decoded : loads.map Site.instruction =
        [⟨entry,(rv_next% entry [1]),.load .ld 11 2 40⟩,⟨(rv_next% entry [1]),callPC,.load .ld 12 2 48⟩] := by
      kernel_rfl
    apply Instruction.link decoded
    erw [PadIntegral.load (op := .ld) (x := (Scan.metadata b).lo)
        bounds.first (congrArg (·+40) sp),
      PadIntegral.load (op := .ld) (x := (Scan.metadata b).hi)
        bounds.last (by exact congrArg (·+48) sp)]
    rfl
  exact Early.run_chain load (SegmentCall.run callPC resultAddr exitPC .metaPage
    0x58 (sites := invoke) (s := args b s) sp)

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) (stock : Stock b c done s.mem)
    (new : .descriptors ∉ done) (sp : s.regs.get 2 = metaSP) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry
      (s.own cpu) rows exitPC (t.own cpu) ∧ Post b c done s t := by
  have start := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (prepare stock.bounds sp)
  have h := Stock.ready (s := called b s) (ra := exitPC) stock p supply pages new
    (by intro bad; contradiction) sp rfl rfl rfl rfl
  obtain ⟨t,segment,post⟩ := Construct.pathAt (rsw := rsw) .metaPage cpu hc bank p cov ram h
  exact ⟨t,start.append segment,Stock.step (s := called b s) stock p supply pages new post,
    (post.regs 2).trans sp,post⟩

end M0.Runtime.Metadata.Mark.MetadataPage
