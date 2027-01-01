import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropProof

/-! Execute Cursor::drop, including both iterations of the lower
tag loop, using the original destructor instruction window. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open LeanRV64D MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

namespace Destructor
open DirectMap.Drop
open PadIntegral (Read)
open Report (Word)

variable {m n : Memory} {root limit : PAddr} {i : Nat}

theorem run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready s root limit) :
    ∃ t, Binary.path phys K cpu cfg Drop.entry (s.own cpu) Drop.rows Drop.exitPC (t.own cpu) ∧
      Post s t root limit := by
  obtain ⟨t,path,out⟩ := Drop.runAt cpu hc image access h.toAt
  exact ⟨t,path,Post.ofAt out⟩

end Destructor
end M0.Runtime.Kspace.Table.Boot.Linear.Fill
