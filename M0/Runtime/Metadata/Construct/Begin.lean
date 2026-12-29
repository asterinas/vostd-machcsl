import M0.Runtime.Metadata.Construct.Count
import M0.Runtime.Metadata.Construct.Loop

/-! Set aside the saved frame in the prologue. The first claim and
counter spill then have the same footprint interface as all subsequent
claims, so a single proof can restore the saved frame on either exit. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Interval)

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

structure Begun (q : SegmentKind) (dst : PAddr) (b : BootConfig) (x : Interval) (s t : State) : Prop where
  regs : Counted q dst x t.regs
  gp : t.regs.get 3 = s.regs.get 3
  trace : ∃ u, Unused.PostAt q dst b x s u ∧ Effects q b x 0 1 u.mem t.mem

variable {q : SegmentKind} {dst ra : PAddr} {s t u v : State} {b : BootConfig} {x : Interval}

theorem ReadyAt.span (h : ReadyAt dst ra b x s) : SpanOK b x := ⟨h.bounds,h.nonempty⟩

theorem Begun.loop (h : ReadyAt dst ra b x s) (p : Plan b) (start : Begun q dst b x s t) :
    Loop q dst b x 1 (entered x t) := by
  obtain ⟨u,init,edit⟩ := start.trace
  have pub : Track.Published (Track.region b) u.mem :=
    ⟨init.writes.keep h.published.beginAt (by decide +kernel),
      init.writes.keep h.published.endAt (by decide +kernel)⟩
  refine ⟨enterPost start.regs,edit.published p h.span h.span.positive pub,?_⟩
  intro j lo hi
  have f := h.span.page hi
  exact edit.cell p h.span h.span.positive f (fun d _ _ => h.span.distinct (by omega) hi)
    (init.cell p f (h.fresh _ (h.span.inside hi) f))

theorem begun (h : ReadyAt dst ra b x s) (p : Plan b)
    (init : Unused.PostAt q dst b x s u) (claim : Fill.PostAt q .first b u v x.lo) :
    Begun q dst b x s (counted x v) := by
  have ready := first h.space init claim
  have gp : v.regs.get 3 = s.regs.get 3 := by rw [claim.regs]; exact init.gp
  have step : Fill.PostAt q .first b u v (frame x 0) := by rw [frameZero]; exact claim
  have spill : Effects q b x 1 1 v.mem (counted x v).mem :=
    Effects.spill (Writes.store _ _ _ _)
  exact ⟨countPost ready,gp,_,init,
    (Effects.single step).trans p h.span (by decide) (Nat.le_refl _) h.span.positive spill⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem start (q : SegmentKind) (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : ReadyAt dst ra b x s) :
    ∃ t : State, Binary.path phys (Tree.token (GF:=GF) cpu b rsw) cpu cfg q.base
      (s.own cpu) (firstRows q) (headPC q x) (t.own cpu) ∧ Begun q dst b x s t := by
  obtain ⟨u,execute,entry⟩ := Unused.runAt q h.toReadyAt
  have access := Tree.access cpu hc b rsw
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ execute
  have fresh := h.fresh x.lo ⟨BitVec.le_refl _,h.nonempty⟩ entry.frame
  have ready := Fill.first p entry fresh
  obtain ⟨v,path,claim⟩ := filled (rsw := rsw) cpu hc bank p cov ram ready
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (countRun h.span (first h.space entry claim))
  exact ⟨counted x v,(setup.append path).append last,begun h p entry claim⟩

end M0.Runtime.Metadata.Construct
