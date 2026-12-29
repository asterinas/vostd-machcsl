import M0.Runtime.Metadata.Construct.Visit
import M0.Runtime.Metadata.Construct.Advance
import M0.Runtime.Metadata.Construct.Effects

/-! The loop resource is the remaining fresh descriptors, the two
published words and the active page tree. A step discharges one fresh
claim and preserves this invariant for every strictly later frame. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Interval)

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

structure Loop (q : SegmentKind) (dst : PAddr) (b : BootConfig) (x : Interval) (i : Nat) (s : State) : Prop where
  regs : Live q dst x i s.regs
  published : Track.Published (Track.region b) s.mem
  fresh : ∀ j, i ≤ j → j < length x → Slot.Cell b s.mem (frame x j)

variable {q : SegmentKind} {dst : PAddr} {s t : State} {b : BootConfig} {x : Interval} {i : Nat}

theorem Loop.step (p : Plan b) (ok : SpanOK b x) (hi : i < length x)
    (h : Loop q dst b x i s) (regs : Live q dst x (i+1) t.regs)
    (edit : Effects q b x i (i+1) s.mem t.mem) : Loop q dst b x (i+1) t := by
  refine ⟨regs,edit.published p ok hi h.published,?_⟩
  intro j first last
  exact edit.cell p ok hi (ok.page last) (fun d _ _ => ok.distinct (by omega) last)
    (h.fresh j (by omega) last)

def loopRows (q : SegmentKind) := bodyRows q ++ Early.code (leaveAt q)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem filled {k : Claim.Kind} {a : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Fill.ReadyAt q k b s a) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Claim.entryAt q k)
      (s.own cpu) (Fill.rowsAt q k) (Fill.exitPCAt q k) (t.own cpu) ∧ Fill.PostAt q k b s t a :=
  ⟨Fill.done q k b s a,Fill.pathAt cpu hc bank p cov ram h,Fill.postOf p h⟩

theorem iteration (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (ok : SpanOK b x) (hi : i < length x) (h : Loop q dst b x i s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (loopPCAt q)
      (s.own cpu) (bodyRows q) (nextPC q x (i+1)) (t.own cpu) ∧
      Effects q b x i (i+1) s.mem t.mem ∧ Loop q dst b x (i+1) t ∧
      t.regs.get 3 = s.regs.get 3 := by
  have access := Tree.access cpu hc b rsw
  have f := ok.page hi
  have ready := claimReady h.regs f (h.fresh i (Nat.le_refl _) hi)
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (visitRun h.regs h.published f)
  obtain ⟨u,path,post⟩ := filled (rsw := rsw) cpu hc bank p cov ram ready
  obtain ⟨claim,gp⟩ := claimPost h.regs post
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (advanceRun ok hi claim)
  have effect : Effects q b x i (i+1) s.mem u.mem := Effects.single (s := located b x i s) (x := x) (i := i) post
  exact ⟨advanced x i u,(first.append path).append last,effect,
    h.step p ok hi (advancePost claim) effect,gp⟩

theorem repeatFrames (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (ok : SpanOK b x) {n : Nat} (remaining : i+n = length x) (h : Loop q dst b x i s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (nextPC q x i)
      (s.own cpu) (loopRows q) (ReturnSegment.entryAt q false) (t.own cpu) ∧
      Effects q b x i (length x) s.mem t.mem ∧ Live q dst x (length x) t.regs ∧
      t.regs.get 3 = s.regs.get 3 := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at remaining
    subst i
    have leavePath := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
      (leaveRun q s)
    refine ⟨s,?_,Effects.spill (.refl ..),h.regs,rfl⟩
    rw [nextPC,ite_eq_left rfl]
    exact Replay.Program.embedTransition leavePath (fun _ hit => List.mem_append_right _ hit)
  | succ n ih =>
    have hi : i < length x := by omega
    obtain ⟨u,step,edit,live,gp⟩ := iteration (rsw := rsw) cpu hc bank p cov ram ok hi h
    obtain ⟨t,rest,writes,endRegs,preserved⟩ := ih (i := i+1) (by omega) live
    refine ⟨t,?_,edit.trans p ok (by omega) hi (Nat.le_refl _) writes,endRegs,preserved.trans gp⟩
    rw [nextPC,ite_eq_right (Ne.symm (Nat.ne_of_lt hi))]
    apply Replay.Program.embedTransition (step.append rest)
    intro _ hit
    exact (List.mem_append.mp hit).elim (List.mem_append_left _) id

end M0.Runtime.Metadata.Construct
