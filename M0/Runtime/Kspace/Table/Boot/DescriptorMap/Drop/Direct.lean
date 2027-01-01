import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Leaves

/-! Return from a complete cursor whose guard is the target table.
At level one no page read is needed. Higher levels scan all written leaves. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes} {allow : PAddr → Prop}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem releaseDirect (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (h : Post b s t child)
    (held : Cursor.Lock.HeldAt b s.mem child (livePage b).level)
    (mapped : Memset.Region b.ram child 4096) (same : width b = livePage b)
    (ok : allow child) (word : PAddr) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ block child 4096 (data b word)) Release.Branch.program returnPC
      iprop(u.own cpu ∗ block child 4096 (data b word)) ∧
      Release.Branch.Returned b t u child cursorDepth allow := by
  cases tag : livePage b with
  | base =>
    obtain ⟨u,path,out⟩ := releaseBase (rsw := rsw) cpu hc image p cov ram h held tag ok
    exact ⟨u,path.frame _,out⟩
  | large l =>
    have enter := ready h p small held tag
    obtain ⟨u,path,out⟩ := releaseLeaves (rsw := rsw) cpu hc image p cov ram small region
      done (same.trans tag) enter mapped (flag (afterDrop h p held)) ok word
    rw [releasedAt h] at path
    exact ⟨u,path,out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
