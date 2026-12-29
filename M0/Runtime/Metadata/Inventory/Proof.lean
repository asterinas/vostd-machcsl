import M0.Runtime.Metadata.Inventory.Effects
import M0.Runtime.Metadata.Construct.Link
import M0.Runtime.Metadata.ResumeScan.Link

/-! Run one constructor per nonempty interval in allocator order.
At each iteration, the suffix equation identifies the actual
successor returned by the executable, including both exit PCs. -/
namespace M0.Runtime.Metadata.Inventory
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Item Model model)

set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

theorem entry_eq (m : Model) : Scan.endpoint m.first = ResumeScan.endpoint m m.first := by
  unfold Model.first
  cases m.select .low with
  | some _ => rfl
  | none =>
    cases high : m.select .high <;>
      simp [Scan.endpoint,ResumeScan.endpoint,ResumeScan.endPC,high]

private theorem beginSweep {m : Model} {b : BootConfig} {s : State}
    (P : PAddr → State → Prop)
    (first : Scan.Outcome m s m.first) (fresh : Slot.Fresh b s.mem)
    (run : ∀ xs, xs <:+ m.pieces → Scan.Outcome m s xs.head? → Remaining b m xs s.mem →
      ∃ t, P (ResumeScan.endpoint m xs.head?) t ∧ Effects b m xs s t) :
    ∃ t, P (Scan.endpoint m.first) t ∧ Effects b m m.pieces s t := by
  have current := first
  rw [m.first_eq] at current
  rw [entry_eq,m.first_eq]
  exact run _ ⟨[],List.nil_append _⟩ current (fun _ _ a _ f => fresh a f)

theorem Effects.post {b : BootConfig} {c : Pools.Cursors} {s t : State}
    (h : Effects b (model b c) (model b c).pieces s t) (fresh : Slot.Fresh b s.mem) :
    Post b c s t :=
  ⟨h.sp,h.gp,h.inputs,h.source,h.shape,h.preserved,
    fun a f other => h.cell a f other (fresh a f),h.occupied⟩

variable {b : BootConfig} {c : Pools.Cursors} {r : FreeRAM} {s : State}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem sweep (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r)
    {xs : List Item} (suffix : xs <:+ (model b c).pieces)
    (inputs : Scan.Inputs (model b c) s.mem)
    (current : Scan.Outcome (model b c) s xs.head?) (source : Mark.Source b s)
    (fresh : Remaining b (model b c) xs s.mem) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (ResumeScan.endpoint (model b c) xs.head?) (s.own cpu) rows
      (exitPC (model b c)) (t.own cpu) ∧ Effects b (model b c) xs s t := by
  have access := Tree.access cpu hc b rsw
  induction xs generalizing s with
  | nil =>
    have empty : Early.run (exitPC (model b c)) s [] imageBank =
        some (exitPC (model b c),s) := rfl
    have path := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ empty
    exact ⟨s,Replay.Program.embedTransition path (List.nil_subset _),Effects.nil inputs current source⟩
  | cons i xs ih =>
    change Scan.Called (model b c) i s at current
    have h := Construct.ready p supply inputs current (fresh i (.head _))
    obtain ⟨u,construct,done⟩ := Construct.path (rsw := rsw) cpu hc bank p cov ram h
    obtain ⟨v,route,scan⟩ := ResumeScan.run (ResumeScan.ready p inputs current done)
    have resume := route.path cpu hc bank access
    have result := scan.outcome
    rw [(model b c).successor_eq suffix] at resume result
    have nextSource := (source.construct p done).scan scan.toProgress
    have remain := fresh.rest p supply suffix done scan.toProgress
    obtain ⟨t,tail,post⟩ := ih ((List.suffix_cons i xs).trans suffix)
      scan.inputs result nextSource remain
    refine ⟨t,?_,post.cons p supply suffix done scan.toProgress⟩
    apply Replay.Program.embedTransition ((construct.append resume).append tail)
    intro row hit
    exact (List.mem_append.mp hit).elim id id

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (h : Ready b c s) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (Scan.endpoint (model b c).first) (s.own cpu) rows (exitPC (model b c)) (t.own cpu) ∧
      Post b c s t := by
  obtain ⟨t,run,post⟩ := beginSweep (m := model b c) (s := s) (b := b)
    (fun pc t => Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg pc
      (s.own cpu) rows (exitPC (model b c)) (t.own cpu)) h.outcome h.fresh
    (fun _ suffix current fresh => sweep (rsw := rsw) cpu hc bank p cov ram supply
      suffix h.inputs current h.source fresh)
  exact ⟨t,run,post.post h.fresh⟩

end M0.Runtime.Metadata.Inventory
