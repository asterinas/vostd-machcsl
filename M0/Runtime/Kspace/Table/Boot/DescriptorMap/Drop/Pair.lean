import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Branches
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseRange

/-! A level-two parent with one pointer recurses into a level-one
leaf table. Its PTE determines the child. The callee itself never reads
that table, so the cursor can keep it as an arbitrary frame. -/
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

variable {inv : Cached.Inventory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem withLeaf (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (tag : width b = .base)
    (enter : Release.Enter.Ready b t child d (scan b .second))
    (mapped : Memset.Region b.ram child 4096) (safe : Has t.mem (Unlock.flag b child) 1)
    (lower : Cursor.Lock.HeldAt b t.mem (Attach.fresh inv) 1)
    (deep : 224 ≤ d) (ok : allow child) (inside : allow (Attach.fresh inv)) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ block child 4096 (Attach.page inv (pivot b))) Release.Branch.program
      (jumpPc (t.regs.get 1)) iprop(u.own cpu ∗ block child 4096 (Attach.page inv (pivot b))) ∧
      Release.Branch.Returned b t u child d allow := by
  obtain ⟨lo,stop⟩ := innerOnly p small region done tag
  exact Release.Branch.withBase (rsw := rsw) cpu hc image p cov ram ok inside enter mapped
    safe stop (pointer inv (pivot b)) (fitsFrame lower.frame small)
    (fun _ _ _ => False.elim (by omega)) lower.frame lower.level (flag lower) deep

theorem releasePair (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (h : Post b s t child)
    (held : Cursor.Lock.HeldAt b s.mem child (livePage b).level)
    (mapped : Memset.Region b.ram child 4096) (root : livePage b = .large .second)
    (tag : width b = .base) (lower : Cursor.Lock.HeldAt b s.mem (Attach.fresh inv) 1)
    (ok : allow child) (inside : allow (Attach.fresh inv)) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ block child 4096 (Attach.page inv (vpn b))) Release.Branch.program returnPC
      iprop(u.own cpu ∗ block child 4096 (Attach.page inv (vpn b))) ∧
      Release.Branch.Returned b t u child cursorDepth allow := by
  obtain ⟨u,path,out⟩ := withLeaf (rsw := rsw) cpu hc image p cov ram small region done tag
    (ready h p small held root) mapped (flag (afterDrop h p held)) (afterDrop h p lower)
    (by decide +kernel) ok inside
  rw [releasedAt h] at path
  rw [show vpn b = pivot b by rw [vpn,root]]
  exact ⟨u,path,out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
