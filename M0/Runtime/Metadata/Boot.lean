import M0.Runtime.Metadata.Prefix

/-! A boot theorem with the last execution premise at the AP call.
The block count for the rest follows from the number of harts. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris M0.Early M0.Runtime.Metadata

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image} {n : Nat}

def CopiesFrom (img : Image) (n : Nat) : Prop :=
  ∃ s t, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (Allocation.invoke,s) ∧
    Arguments i.config s ∧
    program.run i.config.ram Allocation.invoke s (suffixBlocks i.config) = some (KA.fmtWrite,t) ∧
    Report i.config t ∧ Pages i.config s.mem t.mem

/-- Restore the selected hart slot at the last common checkpoint.
Both low-only and spilling allocations consume this same live state. -/
theorem actualCall {allowHigh : Bool} (h : Geometry.Suitable i.config allowHigh)
    (prefixRun : AtCall i.config (i.commonStart img) n) :
    ∃ v, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
        some (Allocation.invoke,v) ∧ Arguments i.config v ∧ Allocation.Space i.config v.mem ∧
      ∃ id : BitVec 32, Report.Word v.mem Rust.hartPA 4 id ∧ id.toNat = (i.hart k).val := by
  let p := i.plan h
  let R := Simulation.suffix Rust.hartPA 4 [hartSpan (i.hart k).val]
  have start : R.holds (i.commonStart img) (i.tailStart k img (i.handoffFile k)) := by
    rw [← replayStart_eq,replay_extends]
    refine ⟨rfl,?_,rfl⟩
    rw [i.commonStart_eq img 0]
    exact i.body_clear img _ _ _ p.layout
  obtain ⟨u,exec,args⟩ := prefixRun
  obtain ⟨v,run,rel⟩ := R.run start exec
  have actual := args.simulate R rel
  have space : Allocation.Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    Allocation.spaceTail i img k (i.handoffFile k) _ _ (i.separatedStart k img p.end_le)
  have mem : v.mem = u.mem ++ [hartSpan (i.hart k).val] := rel.2.2
  obtain ⟨id,word,eq⟩ := Simulation.hart_word (i.hartId_bound k) rel.2.1
  exact ⟨v,run,actual,space.transport (Allocation.runShape run),id,mem.symm ▸ word,eq⟩

theorem fromCall (h : Geometry.Suitable i.config) (mapped : pa.toNat + 40 ≤ 2^39)
    (prefixRun : AtCall i.config (i.commonStart img) n) :
    (∃ count, i.checkBoot k img (n + suffixBlocks i.config) =
      some (n + suffixBlocks i.config,count)) ∧ i.CopiesFrom k img n := by
  let p := i.plan h
  obtain ⟨v,run,actual,space,id,word,eq⟩ := i.actualCall k h prefixRun
  obtain ⟨t,rest,report,pages,kept⟩ := complete p (i.linearBound p mapped)
    space actual
  refine ⟨i.checkBoot_of_run k (Replay.Program.chain run rest) report ?_ (Nat.le_refl _),
    v,t,run,actual,rest,report,pages⟩
  exact ⟨id,kept id word,eq⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

/-- The Iris checkpoint, execution report and page copies use the same run length.
The entry path supplies the predicate on checkpoints. -/
abbrev formatAt (img : Image) (ap : Nat) (entry : Checkpoint GF → Prop) : Prop :=
  let blocks := ap + suffixBlocks i.config
  entry (i.formatPoint k img blocks) ∧
    (∃ count, i.Result k img blocks count) ∧ i.CopiesFrom k img ap

abbrev reachesFormat (img : Image) (entry : Checkpoint GF → Prop) : Prop :=
  ∃ ap, i.formatAt k img ap entry

theorem bootFromCall (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (h : Geometry.Suitable i.config)
    (prefixRun : AtCall i.config (i.commonStart img) n) :
    i.formatAt (GF := GF) k img n (i.bootTo k a img) := by
  have mapped : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) args.mapped
  obtain ⟨⟨count,ok⟩,pages⟩ := i.fromCall k h mapped prefixRun
  obtain ⟨wp,result⟩ := i.bootFormat (GF := GF) k a args linked fits ok
  exact ⟨wp,⟨count,result⟩,pages⟩

theorem supervisorFromCall (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) (h : Geometry.Suitable i.config)
    (prefixRun : AtCall i.config (i.commonStart img) n) :
    i.formatAt (GF := GF) k img n (i.supervisorTo k img) := by
  obtain ⟨⟨count,ok⟩,pages⟩ := i.fromCall k h mapped prefixRun
  obtain ⟨wp,result⟩ := i.supervisorFormat (GF := GF) k linked fits reserved mapped ok
  exact ⟨wp,⟨count,result⟩,pages⟩

end M0.Runtime.Input
