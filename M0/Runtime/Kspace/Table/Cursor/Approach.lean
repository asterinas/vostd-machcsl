import M0.Runtime.Kspace.Table.Cursor.Link
import M0.Runtime.Kspace.Table.Cursor.New.Link
import M0.Runtime.Kspace.Table.Cursor.Find.Link

/-! Follow the direct-map caller and the cursor's stack frame to
the page selected for locking. The narrow path decodes the root's
first kernel pointer from the owned bytes. The wide path retains
the root itself. Both return the entire root page unchanged. -/
namespace M0.Runtime.Kspace.Table.Cursor.Approach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

def rows := (Cursor.rows ++ New.rows) ++ Find.rows

variable {s t : State} {root limit child : PAddr} {x : BitVec 32}
    {d : Nat} {f : Bytes} {bank : RamBank}

structure Ready (bank : RamBank) (s : State) (root limit child : PAddr) (x : BitVec 32)
    (d : Nat) (f : Bytes) : Prop extends Cursor.Ready s root limit x d where
  aligned : root.toNat % 4096 = 0
  depth : 240 ≤ d
  lookup : Find.Lookup bank root child f

def Post (s t : State) (root limit child : PAddr) (x : BitVec 32) (d : Nat) : Prop :=
  ∃ u v, Cursor.Post s u root limit x d ∧ New.Post u v root limit d ∧
    Find.Post v t root limit child

theorem Post.selected (h : Post s t root limit child x d) :
    t.regs.get 9 = Find.chosen root limit child := by
  obtain ⟨_,_,_,_,picked⟩ := h
  exact picked.table

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc image access ram

theorem run (h : Ready bank s root limit child x d f) :
    ∃ t, Binary.path phys K cpu cfg Cursor.entry iprop(s.own cpu ∗ block root 4096 f)
      rows Find.exitPC iprop(t.own cpu ∗ block root 4096 f) ∧ Post s t root limit child x d := by
  obtain ⟨u,call,started⟩ := Cursor.run cpu hc image access h.toReady
  obtain ⟨v,entered,saved⟩ := New.run cpu hc image access
    (New.fromCaller h.toReady started h.depth h.aligned)
  obtain ⟨t,walk,found⟩ := Find.run cpu hc image access ram saved.find h.lookup
  exact ⟨t,((call.append entered).frame _).append walk,u,v,started,saved,found⟩

end M0.Runtime.Kspace.Table.Cursor.Approach
