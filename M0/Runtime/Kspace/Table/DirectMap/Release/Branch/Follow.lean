import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Link
import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Bounds

/-! The last selected entry is the first one inspected on release.
Pass a smaller slice to the callee and keep the caller's saved frame. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

structure Call (b : BootConfig) (s t : State) (a child : PAddr) (d : Nat) (r : Slice)
    (i : Nat) : Prop where
  trace : ∃ u, Enter.Post b s u a d r ∧ Post u t child r i

variable {l : Depth}

theorem Call.stack (out : Call b s t a child d r i) :
    t.regs.get 2 = Enter.sp d ∧ Walk.StackSpace t.mem ∧
      Writes s.mem t.mem (physical (Enter.sp d)) 112 := by
  obtain ⟨u,h,done⟩ := out.trace
  rw [done.mem]
  exact ⟨(done.keeps 2 (by decide)).trans h.stack,h.space,h.writes⟩

theorem Call.level (out : Call b s t a child d r i) (p : Plan b) (room : Enter.Room d)
    {target : PAddr} {level : BitVec 8} (frame : Slot.Frame b target)
    (value : Report.Word s.mem (Slot.pa b target 0 + 3) 1 level) :
    Report.Word t.mem (Slot.pa b target 0 + 3) 1 level := by
  have addr : (Slot.pa b target 0 + 3).toNat = (Slot.pa b target 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)
  have after := Nat.le_trans Root.stackBelow (frame.afterDataAt p 0 (by decide))
  exact out.stack.2.2.keep value (.inl (Nat.le_trans room.below (by omega)))

theorem Call.room (h : Enter.Room d) (depth : 224 ≤ d) : Enter.Room (d-112) := by
  have := h.aligned
  have := h.upper
  exact ⟨by omega,by omega,by omega⟩

theorem Call.enter (out : Call b s t a child d r i) (p : Plan b)
    (h : Enter.Ready b s a d r) (depth : 224 ≤ d) (last : r.stop = i+1)
    (rank : r.depth.width = 512*l.width)
    (bound : r.base.toNat + r.stop*r.depth.width < 2^64)
    (frame : Slot.Frame b child) (level : Report.Word s.mem (Slot.pa b child 0 + 3) 1 l.level) :
    Enter.Ready b t child (d-112) (Descend.child r i l) := by
  obtain ⟨sp,live,_⟩ := out.stack
  obtain ⟨_,_,sent⟩ := out.trace
  have idx := Slice.indices h.valid
  exact ⟨Call.room h.room depth,sp,live,frame,out.level p h.room frame level,
    sent.ptr,sent.base,sent.low,sent.high,Descend.validChild h.valid (by omega)
      (by omega) rank bound⟩

theorem Call.flag (out : Call b s t a child d r i) (p : Plan b) (room : Enter.Room d)
    {target : PAddr} (frame : Slot.Frame b target) (has : Has s.mem (Unlock.flag b target) 1) :
    Has t.mem (Unlock.flag b target) 1 := by
  obtain ⟨v,hit⟩ := has
  exact ⟨v,out.stack.2.2.keep hit (.inl (Nat.le_trans room.below
    (Nat.le_trans Root.stackBelow (Unlock.flag_high frame p))))⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem follow (h : Enter.Ready b s a d r) (region : Memset.Region b.ram a 4096)
    (last : r.stop = i+1) (slot : Table.Enter.selected f i = Encode.encoded child 0)
    (fits : Encode.Fits child) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
       iprop(s.own cpu ∗ block a 4096 f) (Release.rows ++ extra) entryPC
       iprop(t.own cpu ∗ block a 4096 f) ∧ Call b s t a child d r i := by
  obtain ⟨u,path,out⟩ := Enter.run (rsw := rsw) cpu hc image p cov ram h
  obtain ⟨t,down,post⟩ := run (rsw := rsw) cpu hc image p cov ram (ofEnter h out region last slot fits)
  refine ⟨t,Replay.Program.embedTransition ((path.frame _).append down) ?_,u,out,post⟩
  intro row hit
  rcases List.mem_append.mp hit with first | rest
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ first))
  exact included rest

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
