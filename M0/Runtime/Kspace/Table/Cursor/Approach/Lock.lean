import M0.Runtime.Kspace.Table.Cursor.Approach
import M0.Runtime.Kspace.Table.Cursor.Lock.Link
import M0.Runtime.Kspace.Table.Cursor.Node

/-! Lock the descriptor selected by the cursor and issue the
recursive call for the direct-map range. The caller keeps the
root and the three high bytes of the lock word. -/
namespace M0.Runtime.Kspace.Table.Cursor.Approach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

def lockRows := rows ++ Lock.rows

variable {b : BootConfig} {s t : State} {root limit child : PAddr}
    {x : BitVec 32} {d : Nat} {f : Bytes}

def Locked (b : BootConfig) (s t : State) (root limit child : PAddr) (x : BitVec 32)
    (d : Nat) : Prop :=
  ∃ u y, Post s u root limit child x d ∧
    Lock.Cell b s.mem (Find.chosen root limit child) limit y ∧
    Lock.Post b u t (Find.chosen root limit child) limit y d

theorem Locked.level (h : Locked b s t root limit child x d) :
    t.regs.get 8 = Cursor.level limit ∧
    t.regs.get 22 = Slot.va (Find.chosen root limit child) 0 ∧
    t.regs.get 14 = Allocation.direct 0 ∧ t.regs.get 15 = Allocation.direct limit := by
  obtain ⟨_,_,_,_,post⟩ := h
  exact ⟨post.level,post.descriptor,post.start,post.stop⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem lock (h : Ready b.ram s root limit child x d f)
    (node : Node b s.mem (Find.chosen root limit child) (Lock.byteLevel limit)) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.entry
      iprop(s.own cpu ∗ block root 4096 f) lockRows Lock.exitPC
      iprop(t.own cpu ∗ block root 4096 f) ∧ Locked b s t root limit child x d := by
  obtain ⟨u,path,trace⟩ := run cpu hc image (Tree.access cpu hc b rsw) ram h
  obtain ⟨y,cell⟩ := Lock.Cell.ofNode node
  have ready : Lock.Ready b u (Find.chosen root limit child) limit y d := by
    obtain ⟨_,_,start,frame,walk⟩ := trace
    exact Lock.fromCaller p h.toReady start frame walk cell h.depth
  obtain ⟨t,last,post⟩ := Lock.run (rsw := rsw) cpu hc image p cov ram ready
  exact ⟨t,path.append (last.frame _),u,y,trace,cell,post⟩

end M0.Runtime.Kspace.Table.Cursor.Approach
