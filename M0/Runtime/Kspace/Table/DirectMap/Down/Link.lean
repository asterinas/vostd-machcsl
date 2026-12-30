import M0.Runtime.Kspace.Table.DirectMap.Down.Proof

/-! The caller can frame the entire table across this prefix. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Down
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)
open Cursor.Dfs.Start (Depth ppnMask)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {s : State} {a limit va : PAddr} {i d : Nat} {l : Depth}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runAt (h : ReadyAt s a d l va i) :
    ∃ t, Binary.path phys K cpu cfg comparePC (s.own cpu) compareRows exitPC (t.own cpu) ∧
      PostAt s t a d l i :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (executeAt h),postAt h⟩

theorem validAt (h : ReadyAt s a d l va i) :
    (contractAt (GF := GF) cpu s a d l i).Valid phys K cpu cfg :=
  Segment.valid cpu hc image access ⟨_,executeAt h,postAt h⟩

theorem run (h : Ready s a d limit va i) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a d limit i :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem valid (h : Ready s a d limit va i) :
    (contract (GF := GF) cpu s a d limit i).Valid phys K cpu cfg :=
  Segment.valid cpu hc image access ⟨_,execute h,post h⟩

end M0.Runtime.Kspace.Table.DirectMap.Down
