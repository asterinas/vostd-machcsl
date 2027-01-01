import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Back

/-! Restore the parent's scan parameters and saved registers after a
recursive release, then release the parent's own lock. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

theorem Call.returnPC (out : Call b s t a child d r i) :
    jumpPc (t.regs.get 1) = stepPC := by
  obtain ⟨_,_,sent⟩ := out.trace
  rw [sent.ra]
  decide +kernel

theorem Call.args (out : Call b s t a child d r i) (last : r.stop = i+1)
    (ret : Returned b t u child (d-112) allow) : Scan.Args u a (i+1) r.first := by
  obtain ⟨v,pre,sent⟩ := out.trace
  have args : Scan.Args v a (i+1) r.first := last ▸ pre.args
  exact ⟨(ret.regs 21 (by decide)).trans ((sent.keeps 21 (by decide)).trans args.count),
    (ret.regs 22 (by decide)).trans ((sent.keeps 22 (by decide)).trans args.lower),
    (ret.regs 23 (by decide)).trans ((sent.keeps 23 (by decide)).trans args.bound),
    (ret.regs 24 (by decide)).trans ((sent.keeps 24 (by decide)).trans args.cursor)⟩

theorem Call.finish (out : Call b s t a child d r i) (p : Plan b)
    (h : Enter.Ready b s a d r) (flag : Has s.mem (Unlock.flag b a) 1)
    (ret : Returned b t u child (d-112) allow) (scan : Scan.Post u w r.first) :
    Finish.Ready b s w a d := by
  obtain ⟨v,pre,sent⟩ := out.trace
  refine ⟨⟨h.frame,?_,?_⟩,h.room.layout,?_,?_,?_,?_,?_⟩
  · change w.regs.get 8 = _
    rw [scan.keeps 8 (by decide),ret.regs 8 (by decide),sent.keeps 8 (by decide),pre.node]
  · rw [scan.mem]
    apply ret.edits.has
    rw [sent.mem]
    exact pre.writes.has flag
  · rw [scan.mem]
    apply ret.edits.saved p h.room
    rw [sent.mem]
    exact pre.saved
  · rw [scan.keeps 2 (by decide),ret.regs 2 (by decide),sent.keeps 2 (by decide),pre.stack]
  · rw [h.stack,show Enter.bytes.signExtend 64 = BitVec.ofNat 64 112 by decide,
      Enter.sp,Stack.plus,Nat.sub_add_cancel h.room.lower]
  · rw [scan.keeps 3 (by decide),ret.gp,sent.keeps 3 (by decide),pre.gp]
  rw [scan.keeps 4 (by decide),ret.tp,sent.keeps 4 (by decide),pre.tp]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem unwind (ok : allow a) (h : Enter.Ready b s a d r) (region : Memset.Region b.ram a 4096)
    (flag : Has s.mem (Unlock.flag b a) 1) (last : r.stop = i+1)
    (out : Call b s t a child d r i) (ret : Returned b t u child (d-112) allow)
    (leaves : ∀ j, r.first ≤ j → j < i → Scan.Leaf (Table.Enter.selected f j)) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg stepPC
       iprop(u.own cpu ∗ block a 4096 f) (Release.rows ++ extra) (jumpPc (s.regs.get 1))
       iprop(z.own cpu ∗ block a 4096 f) ∧ Returned b s z a d allow := by
  have idx := Slice.indices h.valid
  obtain ⟨w,steps,scan⟩ := back (rsw := rsw) cpu hc image ram region (out.args last ret)
    (by omega) (by omega) leaves
  obtain ⟨z,fence,done⟩ := Finish.run (rsw := rsw) cpu hc image p cov ram (out.finish p h flag ret scan)
  have unlock := done.writes
  rw [scan.mem] at unlock
  refine ⟨z,Replay.Program.embedTransition (steps.append (fence.frame _)) ?_,
    done.toRestored,done.unlocked,.seq (.push out.stack.2.2 (Nat.le_of_eq h.room.beginAt))
      (.seq (ret.edits.raise (by omega)) (.unlock h.frame unlock done.unlocked ok))⟩
  intro row hit
  simp only [Release.rows,List.mem_append] at hit ⊢
  grind only

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
