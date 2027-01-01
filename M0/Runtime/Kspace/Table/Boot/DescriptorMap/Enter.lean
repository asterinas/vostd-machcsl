import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Level
import M0.Runtime.Kspace.Table.DirectMap.Enter.Link

/-! Feed the serialized descriptor request to CursorMut::map.
Both the direct map and this descriptor map use the same instruction
proof, including the upper bound and virtual alignment checks. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {r : FreeRAM} {parent : PAddr}
    {x : BitVec 32} {i d : Nat} {xs : List PAddr}

theorem Entered.size (h : Entered img b s t z r a x word parent) :
    z.regs.get 12 = length b :=
  h.post.size.trans (virtualLength b)

theorem Entered.current (h : Entered img b s t z r a x word parent)
    (small : Cursor.wide b.limit = false) : z.regs.get 11 = (guard b).level :=
  h.post.current.trans (liveTag small)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
include hc image p

theorem Mapping.enter (small : Cursor.wide b.limit = false) (region : Backed b)
    (h : Mapping img b s t r a x word parent) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      (t.own cpu) DirectMap.Enter.rows (enteredPC b) (z.own cpu) ∧
      Entered img b s t z r a x word parent := by
  have input := h.input p small region
  obtain ⟨z,path,out⟩ := DirectMap.Enter.runCursor cpu hc image (Tree.access cpu hc b rsw) input
  exact ⟨z,path,h,out,
    DirectMap.objectKeepAt cursorRoom h.request.object out.writes (by decide +kernel),
    h.request.supply.stack p out.writes (by decide +kernel),
    (out.keeps 3 (by decide)).trans h.request.gp,input.bound⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
