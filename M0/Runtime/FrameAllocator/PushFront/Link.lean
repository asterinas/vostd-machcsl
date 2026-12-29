import M0.Runtime.FrameAllocator.PushFront.Proof

/-! Link all empty-list paths under the descriptor translation.
The order and links are accessed dynamically, while the list and
counter live in the linked kernel data window. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf}
    {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {assigned : Bool} {id total : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)

omit [Board] [BootWindow] [CurCtx] in
theorem both (q : Bool) :
    ∀ x ∈ identityRows q ++ tagRows q, x ∈ tagRows true ++ (newRows ++ tagRows false) := by
  cases q
  · exact fun _ hit => List.mem_append_right _ hit
  exact fun _ hit => List.mem_append_left _ hit

include hc bank

theorem pathAt {K : IProp GF} (access : Mapped.Access cpu cfg K)
    (dyn : ∀ j, j < 8 → Claim.Dynamic cpu cfg K (Slot.va lo j) (Slot.pa b lo j))
    (l : Layout b lo k) (h : Ready b r s lo k assigned id total)
    (nz : id ≠ 0) (safe : id.toNat < 2^63-1) :
    ∃ u, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (u.own cpu) ∧
      Post b r s u lo k id total := by
  have read := checkPath cpu hc bank access (dyn 2 (by decide)) h nz
  obtain ⟨t,assignedId,tagged⟩ := tagPath cpu hc bank access l h safe
  have send := publishPath cpu hc bank access (dyn 7 (by decide)) assigned tagged
  have branch : Binary.path phys K cpu cfg (branchPC assigned)
      ((checked s k (if assigned then id else 0)).own cpu)
      (tagRows true ++ (newRows ++ tagRows false)) bodyPC ((before b lo k id t).own cpu) :=
    Replay.Program.embedTransition (assignedId.append send) (both assigned)
  have publish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (publishRun l tagged)
  have nodes := linkPath cpu hc access dyn l tagged
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (Early.run_chain (countRun l tagged) (restoreRun l h tagged))
  exact ⟨_,(read.append branch).append ((publish.append nodes).append finish),postOf l h tagged⟩

variable {rsw : Nat → BitVec 2} (access : Mapped.Access cpu cfg (Tree.token (GF := GF) cpu b rsw))
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include access p cov ram

theorem path (h : Ready b r s lo k assigned id total)
    (nz : id ≠ 0 := by decide) (safe : id.toNat < 2^63-1 := by decide) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows exitPC (t.own cpu) ∧ Post b r s t lo k id total :=
  pathAt cpu hc bank access (Slot.dynamic cpu hc p cov ram h.frame) (layout p h.frame h.small)
    h nz safe

theorem valid (h : Ready b r s lo k assigned id total)
    (nz : id ≠ 0 := by decide) (safe : id.toNat < 2^63-1 := by decide) :
    (contract (GF := GF) cpu b r s lo k id total).Valid phys (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  obtain ⟨t,run,post⟩ := path cpu hc bank access p cov ram h nz safe
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply run.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.PushFront
