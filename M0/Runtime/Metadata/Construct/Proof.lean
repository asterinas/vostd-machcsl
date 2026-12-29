import M0.Runtime.Metadata.Construct.Begin
import M0.Runtime.Metadata.Construct.Post

/-! Finish a nonempty constructor call. A single page takes the
copy-before-return branch. Every longer interval enters the counted
loop and leaves with the endpoint already in the return register. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Interval)

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

variable {q : SegmentKind} {dst ra : PAddr} {s t u v : State} {b : BootConfig} {x : Interval}

theorem restore {single : Bool} (h : ReadyAt dst ra b x s) (p : Plan b)
    (init : Unused.PostAt q dst b x s u)
    (effect : Effects q b x 0 (length x) u.mem t.mem) (regs : Counter q dst x t.regs)
    (hi : t.regs.get (if single then 12 else 6) = x.hi) :
    ReturnSegment.ReadyAt q dst ra single s.regs t x :=
  ⟨h.dest,h.even,h.ret,h.spAt,effect.saved p h.span (Nat.le_refl _) init.saved,
    fun hit => effect.has (init.writes.has (h.space hit)),regs.sp,regs.result,regs.base,hi⟩

theorem smallSub (q : SegmentKind) : firstRows q ++ ReturnSegment.rowsAt q true ⊆ rowsAt q := by
  intro _ hit
  exact (List.mem_append.mp hit).elim
    (fun h => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))) (List.mem_append_right _)

theorem largeSub (q : SegmentKind) :
    firstRows q ++ Early.code (moreAt q) ++ loopRows q ++ ReturnSegment.rowsAt q false ⊆ rowsAt q := by
  rw [loopRows,ReturnSegment.suffixAt]
  intro _ hit
  rcases List.mem_append.mp hit with h | h
  · rw [← List.append_assoc] at h
    exact List.mem_append_left _ h
  exact List.mem_append_right _ (List.mem_of_mem_tail h)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem pathAt (q : SegmentKind) (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : ReadyAt dst ra b x s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg q.base
      (s.own cpu) (rowsAt q) ra (t.own cpu) ∧ PostAt q dst b x s t := by
  obtain ⟨u,first,beginCall⟩ := start (rsw := rsw) q cpu hc bank p cov ram h
  obtain ⟨v,init,effect⟩ := beginCall.trace
  have access := Tree.access cpu hc b rsw
  by_cases one : length x = 1
  · rw [headPC,ite_eq_left one] at first
    have all : Effects q b x 0 (length x) v.mem u.mem := by rw [one]; exact effect
    have high : u.regs.get 12 = x.hi :=
      beginCall.regs.nextFrame.trans (by rw [← one]; exact h.span.stop)
    have back := restore (single := true) h p init all beginCall.regs.toCounter high
    obtain ⟨out,lastRun,ret⟩ := ReturnSegment.runAt back
    have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ lastRun
    exact ⟨out,Replay.Program.embedTransition (first.append last) (smallSub q),h.span,
      _,_,init.writes,all,beginCall.gp,ret⟩
  rw [headPC,ite_eq_right one] at first
  have enter := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (enterRun beginCall.regs)
  have positive := h.span.positive
  obtain ⟨w,rest,edit,endRegs,gp⟩ := repeatFrames (rsw := rsw) cpu hc bank p cov ram
    h.span (n := length x - 1) (by omega) (beginCall.loop h p)
  rw [nextPC,ite_eq_right one] at rest
  have all := effect.trans p h.span (by decide) positive (Nat.le_refl _) edit
  have back := restore (single := false) h p init all endRegs.toCounter
    (endRegs.frameAt.trans h.span.stop)
  obtain ⟨out,lastRun,ret⟩ := ReturnSegment.runAt back
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ lastRun
  exact ⟨out,Replay.Program.embedTransition (((first.append enter).append rest).append last) (largeSub q),
    h.span,_,_,init.writes,all,gp.trans beginCall.gp,ret⟩

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b x s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Claim.fromUnused
      (s.own cpu) rows Scan.returnPC (t.own cpu) ∧ Post b x s t :=
  pathAt .early cpu hc bank p cov ram h

end M0.Runtime.Metadata.Construct
