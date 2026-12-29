import M0.Runtime.Metadata.Inventory.Link
import M0.Runtime.Metadata.Mark.Start.Link

/-! Join the initial search, each nonempty segment and both possible
exits. The resumed search reuses rows of the original scan. -/
namespace M0.Runtime.Metadata.Inventory
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris M0.Regions.Normalize

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure Completed (b : BootConfig) (c : Pools.Cursors) (s t : State) : Prop where
  history : ∃ u v, Scan.Post (Scan.model b c) s u ∧ Post b c u v ∧
    Mark.Start.Post v t (layoutFor b).regions.length

variable {b : BootConfig} {c : Pools.Cursors} {s t : State} {a : PAddr}

theorem Completed.keep {n : Nat} {x : BitVec (8*n)} (h : Completed b c s t)
    (old : Report.Word s.mem a n x) (ok : stable a n := by decide +kernel) :
    Report.Word t.mem a n x := by
  obtain ⟨u,v,scan,post,last⟩ := h.history
  rw [last.mem]
  exact post.keep (scan.edit.keep old ok.2.2.2.2) ok

theorem Completed.published (h : Completed b c s t) :
    Track.Published (Track.region b) t.mem := by
  obtain ⟨u,v,_,post,last⟩ := h.history
  rw [last.mem]
  exact post.inputs.published

theorem Completed.cells (h : Completed b c s t) (f : Slot.Frame b a) :
    (Used (Scan.model b c) a → Fill.Owned b t.mem a) ∧
    (¬ Used (Scan.model b c) a → Slot.Cell b t.mem a) := by
  obtain ⟨u,v,_,post,last⟩ := h.history
  rw [last.mem]
  exact ⟨post.used f,post.unused f⟩

theorem scanSubset : Scan.rows ⊆ rows := by
  unfold Scan.rows rows ResumeScan.rows ResumeScan.sites Early.code
  rw [List.map_append]
  exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)

theorem toRegions [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {r : FreeRAM}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (start : Scan.Ready (Scan.model b c) s)
    (source : ∀ {u}, Scan.Post (Scan.model b c) s u → Mark.Source b u)
    (fresh : Slot.Fresh b s.mem) :
    ∃ t : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      Scan.entry (s.own cpu) (rows ++ Mark.Start.rows) Mark.Start.loopPC (t.own cpu) ∧
      Completed b c s t := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,first,scan⟩ := Scan.run start
  obtain ⟨v,sweep,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply
    (ready scan (source scan) (scan.fresh p fresh))
  obtain ⟨t,route,last⟩ := Mark.Start.route (((Scan.model b c).select .high).isSome)
    (Mark.Start.ready post.source)
  refine ⟨t,?_,⟨u,v,scan,post,last⟩⟩
  have all := (first.path cpu hc bank access).append sweep
  have block := Replay.Program.embedTransition (ys := rows) all
    (fun _ h => (List.mem_append.mp h).elim (fun hit => scanSubset hit) id)
  exact Binary.path.append block (route.path cpu hc bank access)

end M0.Runtime.Metadata.Inventory
