import M0.Runtime.Format.Spill
import M0.Runtime.Format.RecordAt

/-! Extend the certified metadata call with the formatter's first block.
The stack and registers come from the same boot execution. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta Iris

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Format

def goal (blocks : Nat) : Goal :=
  ⟨blocks + 1,tagPC,fun s =>
    decide (s.regs.get 2 = localSP ∧ s.regs.get 8 = logSP + 0x28 ∧
      s.regs.get 9 = KA.roStart + 0x3798 ∧ s.regs.get 11 = 0 ∧
      s.regs.get 18 = KA.serialPort + 2)⟩

theorem observed (blocks : Nat) (r : RegMap) (xs : Bytes) (m : Memory) :
    (goal blocks).observe (Node.frame (regs r) xs m) = true := by
  apply decide_eq_true
  repeat' first | apply And.intro | kernel_rfl

private theorem head {m : Memory} {xs : Bytes} {tail : Memory}
    (h : m.map View.area = (⟨initStackPA,initStackSize,xs⟩ :: tail).map View.area) :
    ∃ st rest, m = ⟨initStackPA,initStackSize,st⟩ :: rest := by
  rcases m with _ | ⟨⟨base,len,st⟩,rest⟩
  · simp only [List.map_nil,List.map_cons] at h
    contradiction
  have eq := (List.cons.inj h).1
  obtain ⟨a,b⟩ := View.Interval.mk.inj eq
  have e : base = initStackPA := BitVec.eq_of_toNat_eq a
  change len = initStackSize at b
  exact ⟨st,rest,by rw [e,b]⟩

def Reached (img : Image) (b : BootConfig) (s : State) (n : Nat) : Prop :=
  ∃ r xs m, Origin img b s n r xs m ∧ ReadOnly img (Node.Cpus.memory (spill r xs) m) ∧
    extended.run b.ram KA.nodeFind s (n+1) =
      some (tagPC,Node.frame (regs r) (spill r xs) m)

end Format

namespace Input
open Format

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem runToTag {ap count : Nat} (h : Geometry.Suitable i.config)
    (call : i.callWithConstants img ap) (copies : i.CopiesFrom k img ap)
    (old : i.Result k img (ap + Metadata.suffixBlocks i.config) count) :
    let n := ap + Metadata.suffixBlocks i.config
    i.accepts k img extended (goal n) = true ∧
      Reached img i.config (i.tailStart k img (i.handoffFile k)) n := by
  let n := ap + Metadata.suffixBlocks i.config
  obtain ⟨⟨r,m⟩,_,run,report,_⟩ := old
  have areas := Allocation.runShape run
  obtain ⟨xs,rest,rfl⟩ := Format.head (m := m) areas
  have last : extended.run i.config.ram KA.fmtWrite (Node.frame r xs rest) 1 =
      some (tagPC,Node.frame (regs r) (spill r xs) rest) := by
    rw [Replay.Program.run,prologue (i.plan h).image report.arguments]
    rfl
  have hit : extended.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) (n+1) =
      some (tagPC,Node.frame (regs r) (spill r xs) rest) :=
    Replay.Program.chain (Replay.Program.run_insert Format.fresh run) last
  obtain ⟨post,data,cache⟩ := i.earlyBootPost k h call copies (r := r) (st := xs) (m := rest) run
  refine ⟨?_,r,xs,rest,⟨run,post,cache⟩,ReadOnly.newStack data _,hit⟩
  unfold accepts
  rw [Replay.Program.executeCached_eq,show (goal n).blocks = n+1 by rfl,hit]
  exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,observed n r _ _⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Keep the old report and all per-CPU copies, and certify a second
MachCSL checkpoint after the linked stack stores and branch. -/
def reachesTag (img : Image) (start : Checkpoint GF → Prop) : Prop :=
  ∃ ap, let n := ap + Metadata.suffixBlocks i.config
        i.formatAt k img ap start ∧
        start (i.tailPoint k img extended (goal n)) ∧
        Reached img i.config (i.tailStart k img (i.handoffFile k)) n

theorem reachesTag_of_format {start : Checkpoint GF → Prop} (h : Geometry.Suitable i.config)
    {ap : Nat} (call : i.callWithConstants img ap) (before : i.formatAt k img ap start)
    (resume : ∀ n, i.accepts k img extended (goal n) = true →
      start (i.tailPoint k img extended (goal n))) :
    i.reachesTag k img start := by
  obtain ⟨_,run⟩ := before.2.1
  obtain ⟨accept,post⟩ := i.runToTag k h call before.2.2 run
  exact ⟨ap,before,resume _ accept,post⟩

variable [Reset.StubWindow] (c : Reloc.Certificate img dt i.config.harts)
    (linked : Linked img) (more : ExtraCode img Format.entry.rows)
    (fits : img.fits i.config = true) (h : Geometry.Suitable i.config)

include c linked more fits h in
theorem supervisorTag (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor) :
    i.reachesTag (GF := GF) k img (i.supervisorTo k img) := by
  have mapped := Nat.le_trans (Nat.add_le_add_left i.supported.valid.header pa.toNat)
    (i.mappedOfSuitable h)
  obtain ⟨ap,call⟩ := i.certifiedConstants c h (i.geometryFits h linked.tailLayout fits)
  apply i.reachesTag_of_format k h call
    (i.supervisorFromCall k linked fits reserved mapped h (callWithConstants.atCall i call))
  intro n
  exact i.supervisorRun k img extended (goal n) (linked.toProgramCode.insert more)
    fits reserved mapped (i.geometryFits h linked.tailLayout fits)

include c linked more fits h in
theorem bootTag (a : Reset.Args) (args : i.Stub k a) :
    i.reachesTag (GF := GF) k img (i.bootTo k a img) := by
  obtain ⟨ap,call⟩ := i.certifiedConstants c h (i.geometryFits h linked.tailLayout fits)
  apply i.reachesTag_of_format k h call
    (i.bootFromCall k a args linked fits h (callWithConstants.atCall i call))
  intro n
  exact i.bootRun k img extended (goal n) a args (linked.toProgramCode.insert more)
    fits (i.geometryFits h linked.tailLayout fits)

end Input
end M0.Runtime
