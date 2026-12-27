import M0.Runtime.Metadata.DescriptorComplete

/-! The logger-return segment uses the same checked program as the
boot path to the formatter. The allocation consumes the selected bytes
of the actual physical pool, leaving both remaining cursors usable. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize
open Iris Iris.BI Iris.ProofMode Metadata.Descriptor Geometry

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {s : State}

theorem descriptorInitRun (h : Suitable i.config) (pre : Resume i.config s)
    (map : covered i.config) (xs : Bytes) :
    ∃ k out, 19 ≤ k ∧ k ≤ 22 ∧
      program.run i.config.ram FrameMeta.resumePC (extend i.config s xs)
        (k + FrameMeta.frameCount i.config.ram) = some (exitPC,out) ∧ Done i.config s xs out := by
  have p := Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid)
  obtain ⟨k,t,lo,hi,head,entry⟩ := i.descriptorRun h (pre.extend p xs)
  obtain ⟨out,body,post⟩ := complete p entry (selected i h map)
  exact ⟨k,out,lo,hi,Allocation.transfer head body,post⟩

/-- Read any of the eight doublewords of any initialized descriptor.
Word 6 comes directly from the supplied memory, even on a high allocation. -/
theorem descriptorWord (h : Suitable i.config) (map : covered i.config)
    {xs : Bytes} {out : State} (post : Done i.config s xs out)
    {k j : Nat} (hk : k < FrameMeta.frameCount i.config.ram) (hj : j < 8) :
    Report.Word out.mem (cell (selectedCursor i.config).tail k j) 8
      (if j = 6 then Early.read xs (64 * k + 48) 8 else value j) := by
  obtain ⟨t,entry,init⟩ := post.execution
  split
  · rename_i eq
    subst j
    apply init.untouched k hk
    obtain ⟨rest,mem⟩ := entry.span (Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid))
    rw [mem]
    have off := (selected i h map).offset hk (show 6 < 8 by decide)
    have len := used i.config
    have hit : (spanFor i.config xs).covers (cell (selectedCursor i.config).tail k 6) 8 = true := by
      simp only [spanFor,Span.covers,Bool.and_eq_true,decide_eq_true_eq,off]
      omega
    apply (Allocation.head_word hit).mpr
    have pos : (spanFor i.config xs).offset (cell (selectedCursor i.config).tail k 6) = 64 * k + 48 := by
      rw [Span.offset,off]
      unfold spanFor
      dsimp only
      omega
    rw [Span.read,pos]
    rfl
  · exact init.written k hk j hj (by assumption)

theorem descriptorNext (h : Suitable i.config) {xs : Bytes} {out : State}
    (post : Done i.config s xs out) (ns : List Nat)
    (bounded : ∀ n ∈ ns, Allocation.Batch.Bounded n) :
    Allocation.Batch.Result i.config out (Pools.Cursors.afterMetadata i.config)
      ns i.afterDescriptors machine.ram Allocation.metaFrame :=
  i.issueSequenceAt (f := Allocation.metaFrame) h post.fields post.stack ns bounded

variable [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem descriptorInitPath (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (h : Suitable i.config) (pre : Resume i.config s) (map : covered i.config)
    (real : BootImage) :
    ∃ out : State,
      Mapped.path (GF := GF) cpu c FrameMeta.resumePC
        iprop(s.own cpu ∗ real.pool (i.tailPool.takeRows program.rows).free)
        program.rows exitPC iprop(out.own cpu ∗ real.pool i.afterDescriptors.free) ∧
      Done i.config s (fun j => real.byte ((selectedCursor i.config).tail.toNat + j)) out := by
  let xs := fun j => real.byte ((selectedCursor i.config).tail.toNat + j)
  obtain ⟨_,out,_,_,steps,post⟩ := i.descriptorInitRun h pre map xs
  have path := (program.sound cpu hc i.supported.bank steps).frame (real.pool i.afterDescriptors.free)
  refine ⟨out,path.consequence ?_ .rfl,post⟩
  have take := i.takeDescriptors (GF := GF) h real
  dsimp only at take
  unfold State.own extend
  simp only [owns,Span.own,spanFor,xs,afterDescriptors]
  iintro ⟨⟨Hr,Hm⟩,H⟩
  icases take $$ H with ⟨Hd,H⟩
  iframe

end M0.Runtime.Input
