import M0.Code.Advance
import M0.Runtime.Tail
import M0.Runtime.Metadata.DescriptorComplete
import M0.Runtime.Metadata.DescriptorAccess

/-! The descriptor allocator can run under any checked extension of
the boot program that preserves successful runs. Code reservations stay
in the physical pool accounting across the entire continuation. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize
open Iris Iris.BI Iris.ProofMode Metadata.Descriptor Geometry

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {s : State}

def descriptorPC (b : BootConfig) := nextPC b (descriptorCount b)

theorem descriptorExit (h : Suitable i.config) (map : covered i.config) :
    descriptorPC i.config = exitPC := by
  rw [descriptorPC,(i.descriptorAll h).mpr map,nextPC,ite_eq_right (Nat.lt_irrefl _)]

theorem descriptorRunToBoundary (h : Suitable i.config) (pre : Resume i.config s) (xs : Bytes) :
    ∃ k out, 19 ≤ k ∧ k ≤ 22 ∧
      program.run i.config.ram FrameMeta.resumePC (extend i.config s xs)
        (k + descriptorCount i.config) = some (descriptorPC i.config,out) ∧
      Through i.config s xs out (descriptorCount i.config) := by
  have p := Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid)
  obtain ⟨k,t,lo,hi,head,entry⟩ := i.descriptorRun h (pre.extend p xs)
  obtain ⟨out,body,post⟩ := runThrough p entry (selected i h)
    (n := descriptorCount i.config) (Nat.min_le_left ..) (i.descriptorRoom h)
  exact ⟨k,out,lo,hi,Allocation.transfer head body,post⟩

open M0.Mapped Allocation Blocks in
/-- At a partial endpoint the next decoded store fails the bootstrap
replay's access check. No instruction at that endpoint is retired here. -/
theorem descriptorBlocked (h : Suitable i.config) (short : ¬ covered i.config)
    {xs : Bytes} {out : State} (post : Through i.config s xs out (descriptorCount i.config)) :
    descriptorPC i.config = Metadata.Descriptor.loopPC ∧ program.step i.config.ram Metadata.Descriptor.loopPC out = none := by
  obtain ⟨hk,_,illegal⟩ := i.descriptorBoundary h short
  refine ⟨ite_eq_left hk,?_⟩
  have head : program.step i.config.ram Metadata.Descriptor.loopPC out =
      (Act.run Metadata.Descriptor.loopPC (rv_next% Metadata.Descriptor.loopPC [1]) out (.store .sd 12 0 0xfc8) i.config.ram).bind
        (suffixRun frameMeta_at129 1 i.config.ram) := by kernel_rfl
  rw [head]
  have addr := cellAddr (selectedCursor i.config).tail (descriptorCount i.config) 0
    0xfc8 (by decide)
  simp only [Act.run,Store.run,withWord_eq,applyWord_eq,post.current,addr,Store.width,
    illegal,Bool.false_eq_true,ite_false,Option.map_none,Option.bind_none]

theorem descriptorInitRun (h : Suitable i.config) (pre : Resume i.config s)
    (map : covered i.config) (xs : Bytes) :
    ∃ k out, 19 ≤ k ∧ k ≤ 22 ∧
      program.run i.config.ram FrameMeta.resumePC (extend i.config s xs)
        (k + FrameMeta.frameCount i.config.ram) = some (exitPC,out) ∧ Done i.config s xs out := by
  have run := i.descriptorRunToBoundary h pre xs
  rw [i.descriptorExit h map,(i.descriptorAll h).mpr map] at run
  exact run

/-- Read any of the eight doublewords of any initialized descriptor.
Word 6 comes directly from the supplied memory, even on a high allocation. -/
theorem descriptorWord (h : Suitable i.config)
    {n : Nat} {xs : Bytes} {out : State} (post : Through i.config s xs out n)
    {k j : Nat} (hk : k < n) (hj : j < 8) :
    Report.Word out.mem (cell (selectedCursor i.config).tail k j) 8
      (if j = 6 then Early.read xs (64 * k + 48) 8 else value j) := by
  obtain ⟨t,entry,init⟩ := post.execution
  split
  · rename_i eq
    subst j
    have within := Nat.lt_of_lt_of_le hk post.bound
    apply init.untouched k within
    obtain ⟨rest,mem⟩ := entry.span (Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid))
    rw [mem]
    have off := (selected i h).offset within (show 6 < 8 by decide)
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

/-- A program may add code or reserve extra fetch windows. Only its
effect on already successful executions matters here. -/
def KeepsRuns (p : Replay.Program) : Prop :=
  ∀ {bank : RamBank} {pc dest : PAddr} {s t : State} {n : Nat},
    program.run bank pc s n = some (dest,t) → p.run bank pc s n = some (dest,t)

def afterDescriptorsFor (p : Replay.Program) : FreeRAM :=
  (i.tailPool.takeRows p.rows).takeRange (selectedCursor i.config).tail
    (FrameMeta.bytesFor i.config.ram)

theorem descriptorAvailableFor {p : Replay.Program} {img : Image}
    (h : Suitable i.config) (code : ProgramCode img p) :
    available (i.tailPool.takeRows p.rows).free (selectedCursor i.config).tail
      (FrameMeta.bytesFor i.config.ram) := by
  have prior := (i.descriptorValid h).available (i.descriptorFits h)
  have lo := Metadata.Descriptor.above (Allocation.fromInput i (i.validLayout h)
    (h.room i.supported.valid))
  intro addr beginAddr endAddr
  refine ⟨(prior addr beginAddr endAddr).1,?_⟩
  intro pc mem
  have before := of_decide_eq_true (List.all_eq_true.mp code.below pc mem)
  exact Or.inr (Nat.le_trans before (Nat.le_trans Tail.above (Nat.le_trans lo beginAddr)))

variable [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [BootWindow] in
theorem takeDescriptorsFor {p : Replay.Program} (h : Suitable i.config) (real : BootImage)
    (free : available (i.tailPool.takeRows p.rows).free (selectedCursor i.config).tail
      (FrameMeta.bytesFor i.config.ram)) :
    let a := (selectedCursor i.config).tail
    let n := FrameMeta.bytesFor i.config.ram
    real.pool (i.tailPool.takeRows p.rows).free ⊢@{IProp GF}
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗ real.pool (i.afterDescriptorsFor p).free := by
  have inside := (i.descriptorValid h).inside (i.descriptorFits h)
  refine real.pool_bytes curCtx _ _ _ inside ?_ free (fun _ hp => hp)
  intro j hj
  rw [(BootImage.ram_offset inside j hj).2]

private theorem descriptorInitWithPool (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (h : Suitable i.config) (pre : Resume i.config s)
    (real : BootImage) {p : Replay.Program} (keeps : KeepsRuns p)
    (free : available (i.tailPool.takeRows p.rows).free (selectedCursor i.config).tail
      (FrameMeta.bytesFor i.config.ram)) :
    ∃ out : State,
      Mapped.path (GF := GF) cpu c FrameMeta.resumePC
        iprop(s.own cpu ∗ real.pool (i.tailPool.takeRows p.rows).free)
        p.rows (descriptorPC i.config) iprop(out.own cpu ∗ real.pool (i.afterDescriptorsFor p).free) ∧
      Through i.config s (fun j => real.byte ((selectedCursor i.config).tail.toNat + j)) out
        (descriptorCount i.config) := by
  let xs := fun j => real.byte ((selectedCursor i.config).tail.toNat + j)
  obtain ⟨_,out,_,_,steps,post⟩ := i.descriptorRunToBoundary h pre xs
  have path := (p.sound cpu hc i.supported.bank (keeps steps)).frame
    (real.pool (i.afterDescriptorsFor p).free)
  refine ⟨out,path.consequence ?_ .rfl,post⟩
  have take := i.takeDescriptorsFor (GF := GF) (p := p) h real free
  dsimp only at take
  unfold State.own extend
  simp only [owns,Span.own,spanFor,xs]
  iintro ⟨⟨Hr,Hm⟩,H⟩
  icases take $$ H with ⟨Hd,H⟩
  iframe

theorem descriptorInitPathFor (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (h : Suitable i.config) (pre : Resume i.config s)
    (real : BootImage) {p : Replay.Program} {img : Image} (code : ProgramCode img p)
    (keeps : KeepsRuns p) :
    ∃ out : State,
      Mapped.path (GF := GF) cpu c FrameMeta.resumePC
        iprop(s.own cpu ∗ real.pool (i.tailPool.takeRows p.rows).free)
        p.rows (descriptorPC i.config) iprop(out.own cpu ∗ real.pool (i.afterDescriptorsFor p).free) ∧
      Through i.config s (fun j => real.byte ((selectedCursor i.config).tail.toNat + j)) out
        (descriptorCount i.config) :=
  i.descriptorInitWithPool cpu hc h pre real keeps (i.descriptorAvailableFor h code)

theorem descriptorInitPath (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (h : Suitable i.config) (pre : Resume i.config s) (map : covered i.config)
    (real : BootImage) :
    ∃ out : State,
      Mapped.path (GF := GF) cpu c FrameMeta.resumePC
        iprop(s.own cpu ∗ real.pool (i.tailPool.takeRows program.rows).free)
        program.rows exitPC iprop(out.own cpu ∗ real.pool i.afterDescriptors.free) ∧
      Done i.config s (fun j => real.byte ((selectedCursor i.config).tail.toNat + j)) out := by
  have path := i.descriptorInitWithPool (p := program) cpu hc h pre real (fun ok => ok)
    ((i.descriptorValid h).available (i.descriptorFits h))
  rw [i.descriptorExit h map,(i.descriptorAll h).mpr map] at path
  exact path

end M0.Runtime.Input
