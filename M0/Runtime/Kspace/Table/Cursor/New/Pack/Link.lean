import M0.Runtime.Kspace.Table.Cursor.New.Pack.Proof
import M0.Runtime.Metadata.Scan.Route

/-! Link the returned lock and the eight register values prepared
for the caller's cursor storage. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a limit source hi : PAddr} {g : Guard} {d : Nat} {m m' : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem runAt (h : ReadyAt s a d source hi g) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      PostAt s t a d source hi g := by
  obtain ⟨t,path,post⟩ := execute h
  exact ⟨t,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ path,post⟩

theorem validAt (h : ReadyAt s a d source hi g) :
    (contractAt (GF := GF) cpu s a d source hi g).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := execute h
  exact Route.valid cpu hc bank access ⟨_,.exactRun path,post⟩

theorem run (h : Ready s a limit d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a limit d :=
  runAt cpu hc bank access h

theorem valid (h : Ready s a limit d) :
    (contract (GF := GF) cpu s a limit d).Valid phys K cpu cfg :=
  validAt cpu hc bank access h

end M0.Runtime.Kspace.Table.Cursor.New.Pack
