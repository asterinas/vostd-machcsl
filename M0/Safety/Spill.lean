import M0.Safety.Certified
import M0.Runtime.Allocation.Spill.Report
import M0.Runtime.SelectionProof

/-! A supervisor handoff may exhaust the low pool partway through
initializing AP pages. The common certified prefix includes discovery,
normalization, pool selection and the call to the CPU-local allocator.
The adjacent high pool is the continuation of that same RAM extent. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Regions.Normalize M0.Early Iris Allocation

set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

/-- OSTD picked the high part of the span before the DTB. The pointer
table stays low, but at least one AP copy must use the high cursor. -/
def Geometry.Crossing (b : BootConfig) : Prop :=
  Geometry.Suitable b true ∧ 2^32 < metaStart b ∧
    Pools.lastBytes (layoutFor b) ≤ Pools.middleBytes (layoutFor b)

instance (b : BootConfig) : Decidable (Geometry.Crossing b) := by
  unfold Geometry.Crossing
  infer_instance

theorem Geometry.Crossing.notRoom {b : BootConfig} (h : Geometry.Crossing b) : ¬room b :=
  fun r => Nat.not_le_of_gt h.2.1 (Nat.le_trans r.1 (Nat.min_le_right _ _))

/-- The caller only supplies the board, checked image and raw firmware
inputs. Select the matching hart and decide which geometry is available. -/
def adaptiveFits (m : MachineConfig) (img : Image) (dt : File) (pa : PAddr)
    (fw hid : Nat) : Bool :=
  match selectHart m dt pa fw hid with
  | none => false
  | some s =>
    let b := s.input.config
    img.fits b && decide (Reset.pc.toNat + Reset.size ≤ b.kernelFloor ∧
      (Geometry.Suitable b ∨ Geometry.Crossing b))

theorem adaptiveFits_iff {m : MachineConfig} {img : Image} {dt : File} {pa : PAddr} {fw hid : Nat} :
    adaptiveFits m img dt pa fw hid = true ↔
      ∃ s : Selection m dt pa fw hid,
        img.fits s.input.config = true ∧ Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor ∧
        (Geometry.Suitable s.input.config ∨ Geometry.Crossing s.input.config) := by
  constructor
  · unfold adaptiveFits
    split
    · intro; contradiction
    intro h
    exact ⟨_,(Bool.and_eq_true_iff.mp h).1,of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
  rintro ⟨⟨i,k,rfl⟩,fits,h⟩
  rw [adaptiveFits,i.select]
  exact Bool.and_eq_true_iff.mpr ⟨fits,decide_eq_true h⟩

/-- The platform and boot arguments fix both the resources and the index. -/
theorem Selection.unique {m : MachineConfig} {dt : File} {pa : PAddr} {fw hid : Nat}
    (s t : Selection m dt pa fw hid) : s = t := by
  have found (a : Selection m dt pa fw hid) : selectHart m dt pa fw hid = some a := by
    obtain ⟨i,k,rfl⟩ := a
    exact i.select k
  exact Option.some.inj ((found s).symm.trans (found t))

/-- Common postcondition at the first formatting call. Only the two
cursor values and the memcpy snapshots depend on crossing the split. -/
structure APReport (b : BootConfig) (input : Memory) (t : State) : Prop where
  arguments : FrameMeta.arguments t.regs b
  stack : Report.Stack b t.mem
  published : Report.Published b t.mem
  regions : Report.Regions b t.mem
  copies : Report.Copies b t.mem
  unlocked : Report.Word t.mem Report.alloc 4 0
  low : Report.Word t.mem (Report.alloc + 0x30) 8 (BitVec.ofNat 64 (min (metaStart b) (2^32)))
  high : Report.Word t.mem (Report.alloc + 0x38) 8
    (if 2^32 < metaStart b then BitVec.ofNat 64 (metaStart b) else Pools.highStart (layoutFor b))
  pages : if 2^32 < metaStart b then Spill.Pages b input t.mem else Metadata.Pages b input t.mem

namespace Input
open Geometry Reloc

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

/-- Exact AP snapshots and both cursors refer to the run used for
the MachCSL checkpoint. Its variable cost accounts for the fallback
branches actually taken by early_alloc. -/
def spillAt (img : Image) (start : Checkpoint GF → Prop) : Prop :=
  ∃ (n len : Nat) (s u t : State),
    blocks i.config + 1 ≤ len ∧ len ≤ blocks i.config + 3*(i.config.harts-1) + 1 ∧
    start (i.segmentPoint k img KA.fmtWrite (n+len+57)) ∧
    program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (invoke,s) ∧ Metadata.Arguments i.config s ∧
    program.run i.config.ram invoke s len = some (KA.frameMeta,u) ∧
    Spill.AtMeta (Spill.boot i.config) s.mem u ∧
    program.run i.config.ram KA.frameMeta u 57 = some (KA.fmtWrite,t) ∧
    Spill.Result i.config s.mem t ∧
    ∃ id : BitVec 32, Report.Word t.mem Rust.hartPA 4 id ∧ id.toNat = (i.hart k).val

abbrev reachesSpill (img : Image) : Prop :=
  i.spillAt (GF := GF) k img (i.supervisorTo k img)

omit [Reset.StubWindow] in
theorem spillAt.map {start finish : Checkpoint GF → Prop}
    (done : i.spillAt k img start) (step : ∀ pt, start pt → finish pt) :
    i.spillAt k img finish := by
  obtain ⟨n,len,s,u,t,lo,hi,wp,rest⟩ := done
  exact ⟨n,len,s,u,t,lo,hi,step _ wp,rest⟩

omit [Reset.StubWindow] in
theorem spill_of_run {start : Checkpoint GF → Prop} (c : Certificate img dt i.config.harts)
    (linked : Linked img) (fits : img.fits i.config = true)
    (h : Crossing i.config)
    (resume : ∀ n, i.accepts k img program (segmentGoal KA.fmtWrite n) = true →
      start (i.segmentPoint k img KA.fmtWrite n)) :
    i.spillAt k img start := by
  have p := i.plan h.1
  have ok := i.geometryFits h.1 linked.tailLayout fits
  have header : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable h.1)
  obtain ⟨_,call⟩ := i.certifiedCall c h.1 ok
  obtain ⟨s,run,args,space,id,word,hid⟩ := i.actualCall k h.1 call
  obtain ⟨v,before⟩ := Spill.adjacent space args.contents p h.2.1
    (i.linearBound p header) h.2.2
  obtain ⟨len,u,lo,hi,ap,done⟩ := Spill.fromCaller v args.stack args.gp args.harts before
  obtain ⟨t,log,result,kept⟩ := Spill.AtMeta.logReport v done space args.fixed args.regions h.2.1 h.2.2
  refine ⟨_,len,s,u,t,lo,hi,?_,run,args,ap,done,log,result,id,
    kept.hart (done.keep word (by decide +kernel) (by decide +kernel)),hid⟩
  have steps := Replay.Program.chain (Replay.Program.chain run ap) log
  apply resume
  simp only [accepts,segmentGoal,Replay.Program.executeCached_eq,steps,beq_self_eq_true,Bool.and_true]

/-- A uniform continuation for the low and crossing AP paths. Its
two exact runs identify the pre-copy memory and the final state. -/
def reachesAP (img : Image) : Prop :=
  ∃ (n len : Nat) (s t : State),
    i.supervisorTo k img (i.segmentPoint (GF := GF) k img KA.fmtWrite (n+len)) ∧
    program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (invoke,s) ∧ Metadata.Arguments i.config s ∧
    program.run i.config.ram invoke s len = some (KA.fmtWrite,t) ∧
    APReport i.config s.mem t ∧
    ∃ id : BitVec 32, Report.Word t.mem Rust.hartPA 4 id ∧ id.toNat = (i.hart k).val

omit [Reset.StubWindow] in
theorem apOfSpill (h : Crossing i.config)
    (done : i.reachesSpill (GF := GF) k img) : i.reachesAP (GF := GF) k img := by
  obtain ⟨n,len,s,u,t,_,_,wp,run,args,ap,_,log,r,hart⟩ := done
  rw [Nat.add_assoc n len 57] at wp
  refine ⟨n,len+57,s,t,wp,run,args,Replay.Program.chain ap log,
    ⟨r.endState.args,r.endState.stack,r.published,r.endState.regions,r.copies,
      r.allocator.flag,?_,?_,?_⟩,hart⟩
  · rw [Nat.min_eq_right (Nat.le_of_lt h.2.1)]
    exact r.allocator.cursor
  · rw [ite_eq_left h.2.1]
    exact r.allocator.last
  · rw [ite_eq_left h.2.1]
    exact r.pages

theorem apOfFormat (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (h : Suitable i.config) (done : i.reachesFormat (GF := GF) k img (i.supervisorTo k img)) :
    i.reachesAP (GF := GF) k img := by
  obtain ⟨n,_,⟨_,out,_,ran,_,hart,_⟩,s,t,run,args,ap,r,pages⟩ := done
  have atFmt := Replay.Program.chain run ap
  have eq := (Prod.mk.inj (Option.some.inj (ran.symm.trans atFmt))).2
  subst out
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable h)
  obtain ⟨lock,_,_,_,_,_,lo,hi⟩ := r.allocator
  refine ⟨n,_,s,t,i.supervisorSegment k linked fits reserved bound r.capacity atFmt,run,args,ap,
    ⟨r.arguments,r.stack,r.published,r.regions,r.copies,lock,?_,?_,?_⟩,hart⟩
  · rw [Nat.min_eq_left r.capacity.low]
    exact lo
  · rw [ite_eq_right (Nat.not_lt_of_ge r.capacity.low)]
    exact hi
  · rw [ite_eq_right (Nat.not_lt_of_ge r.capacity.low)]
    exact pages

end Input
end M0.Runtime
