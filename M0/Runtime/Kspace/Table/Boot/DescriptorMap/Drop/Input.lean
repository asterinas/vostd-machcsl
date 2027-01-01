import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Link
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Entry
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Nested

/-! The original lock word is still live after the destructor writes
only the cursor and its saved link. A level-one release returns directly
without touching the page itself. -/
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

theorem room : Release.Enter.Room cursorDepth :=
  ⟨cursorRoom.aligned,by decide +kernel,by decide +kernel⟩

theorem flag {level : BitVec 8} (h : Cursor.Lock.HeldAt b m child level) :
    Has m (Unlock.flag b child) 1 := by
  obtain ⟨_,_,locked⟩ := h.locked
  exact Segment.narrow ⟨_,locked⟩ (by decide)

theorem releasedAt (h : Post b s t child) : jumpPc (t.regs.get 1) = returnPC := by
  rw [h.link]
  decide +kernel

theorem afterDrop {q : PAddr} {level : BitVec 8} (h : Post b s t child) (p : Plan b)
    (held : Cursor.Lock.HeldAt b s.mem q level) :
    Cursor.Lock.HeldAt b t.mem q level :=
  held.keep p h.writes (Nat.le_refl _)

theorem baseReady (h : Post b s t child) (p : Plan b)
    (held : Cursor.Lock.HeldAt b s.mem child (livePage b).level)
    (leaf : livePage b = .base) : Release.Branch.Base.Input b t child cursorDepth := by
  rw [leaf] at held
  have now := afterDrop h p held
  exact ⟨room,h.stack,h.space,now.frame,h.descriptor,now.level,flag now⟩

theorem empty (h : Post b s t child) (p : Plan b)
    (returned : Release.Branch.Returned b t u child cursorDepth allow) :
    ∀ i < 4, PadIntegral.Read imageBank u.mem (DirectMap.Drop.tag cursorDepth i) 8 0 := by
  intro i bound
  have old := h.empty i bound
  refine ⟨old.1,returned.edits.keep p old.2 ?_ ?_⟩
  · rw [DirectMap.Drop.tagPosition cursorRoom bound]
    omega
  rw [DirectMap.Drop.tagPosition cursorRoom bound]
  have high : initStackPA.toNat + (cursorDepth + 96) + 8 ≤ Input.Tail.apPA.toNat := by decide +kernel
  omega

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem releaseBase (h : Post b s t child)
    (held : Cursor.Lock.HeldAt b s.mem child (livePage b).level)
    (leaf : livePage b = .base) (ok : allow child) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      (t.own cpu) Release.Branch.program returnPC (u.own cpu) ∧
      Release.Branch.Returned b t u child cursorDepth allow := by
  obtain ⟨u,path,out⟩ := Release.Branch.Base.run (rsw := rsw) cpu hc image p cov ram
    (baseReady h p held leaf) ok
  rw [releasedAt h] at path
  exact ⟨u,Replay.Program.embedTransition path (fun _ hit => List.mem_append_left _ hit),out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
