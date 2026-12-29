import M0.DeviceTree.ISA.Feature
import M0.Runtime.Reloc.Select
import M0.DeviceTree.ISA.IsaExitResult

/-! Restore the device tree and kernel views at the first CPU walk.
Stack writes stay below the saved registers. The log level, once flag,
and the caller's saved link survive even if their bytes were unknown
to the symbolic evaluator. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Feature
open View M0.Rust.PostFdt

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    {i : Input machine dt pa fw} {img : Image} {n k : Nat}
    {s t u : State} {m : Memory}

theorem layout (shape : m.map area = (i.commonStart img).mem.map area) :
    m.map area = (Select.mem (fun _ => 0) pa dt img ((i.commonStart img).mem.drop 4)).map area := by
  rw [shape,i.commonStart_eq img 0]
  rfl

theorem restore (shape : m.map area = (i.commonStart img).mem.map area)
    (sep : View.separated m) (pub : Discover.Published img pa dt m) :
    ∃ st rest, (Select.mem st pa dt img rest).map area = m.map area ∧
      simulation.rel (Select.mem st pa dt img rest) m :=
  Select.canonical sep (layout shape) pub.file pub.ro pub.desc

structure Result (t u : State) (masks : Masks := .reference) : Prop where
  sp : u.regs.get 2 = KernelInit.frameSP
  gp : bootGP u.regs
  low : Report.Word u.mem IsaExit.lo 8 masks.low
  high : Report.Word u.mem IsaExit.hi 8 masks.high
  keep : ∀ {a n v}, Report.Word t.mem a n v → initStackPA.toNat+0x3ee8 ≤ a.toNat →
    Report.Word u.mem a n v

variable {masks : Masks}

theorem executeIn (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (space : Allocation.Space i.config s.mem)
    (layoutEq : s.mem.map area = (i.commonStart img).mem.map area)
    (pub : Discover.Published img pa dt s.mem)
    (level : Report.Word s.mem Logger.logPA 1 0)
    (beginning : IsaBegin.Result s t) (trace : Verified img dt n masks) :
    ∃ u, program.run i.config.ram KA.cpus t n = some (stop,u) ∧ Result t u masks := by
  have retained : Discover.Published img pa dt t.mem := by
    apply pub.keep space.sep (Discover.above ok)
    intro a n v w lo
    exact beginning.keep w (Nat.le_trans (by decide +kernel) lo)
  have shape := beginning.shape.trans layoutEq
  obtain ⟨st,tail,exactShape,rel⟩ := restore shape
    (space.transport beginning.shape).sep retained
  have rev := Select.reverse rel exactShape
  have src : Node.PublishedFrom pa dt (Snapshot.data pa dt img tail) img := ⟨tail,rfl⟩
  obtain ⟨e,base,eq⟩ := environment i (j := 0) mapped (Nat.zero_le _) rfl t.regs
  have pos : e.base = Rust.linearVA pa := by rw [base,location]; simp
  have a := Enter.access (files i ok mapped src) (i.plan h) pos (src.globals i ok st)
  have acc : Access e (data img dt) i.config.ram
      (Node.blob pa dt :: Snapshot.data pa dt img tail) := by
    refine ⟨?_,a.inside,a.text,a.ro⟩
    intro z addr op x hit
    change featureExtra dt addr op = some x at hit
    cases op <;> try exact a.extra z addr _ x hit
    rw [featureExtra] at hit
    split at hit <;> try contradiction
    subst addr
    cases hit
    have old := simulation.word rev (beginning.keep level (by decide +kernel))
    refine ⟨(i.plan h).legal KA.logLevel 1,0,?_,rfl⟩
    have away : (stack (fun _ => 0)).covers Logger.logPA 1 ≠ true := by decide +kernel
    exact (Allocation.cons_word (s := stack z) away).mpr
      ((Allocation.cons_word (s := stack st) away).mp old)
  obtain ⟨c,exec,final⟩ := trace
  have seed : Match e st initial.cells :=
    stackInit (m := Node.blob pa dt :: Snapshot.data pa dt img tail)
      (simulation.word rev beginning.low) (simulation.word rev beginning.high)
  obtain ⟨xs,localRun,mem,allowed⟩ := exec acc seed
  rw [start,Cut.thaw,entered beginning eq,final.1] at localRun
  have pre : simulation.holds ⟨t.regs, Select.mem st pa dt img tail⟩ t := ⟨rfl,rel⟩
  obtain ⟨u,run,out⟩ := simulation.run pre localRun
  obtain ⟨_,sp,gp,low,high⟩ := final
  refine ⟨u,run,?_,?_,simulation.word out.2 ?_,simulation.word out.2 ?_,?_⟩
  · rw [← out.1]
    change (c.model.regs.eval e).get 2 = _
    rw [Regs.eval_get,sp]; rfl
  · rw [← out.1]
    change (c.model.regs.eval e).get 3 = _
    rw [Regs.eval_get,gp,Value.eval,eq]
    exact beginning.gp
  · apply (stackWord (pos := 0x3cf0) (by decide +kernel) (by decide +kernel)).mpr
    rw [mem.lookup low,trunc8]; rfl
  · apply (stackWord (pos := 0x3cf8) (by decide +kernel) (by decide +kernel)).mpr
    rw [mem.lookup high,trunc8]; rfl
  intro a n v w high
  exact simulation.word out.2 (outside allowed (simulation.word rev w) high)

theorem execute (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (old : i.AtExtension img k s) (pub : Discover.Published img pa dt s.mem)
    (level : Report.Word s.mem Logger.logPA 1 0)
    (beginning : IsaBegin.Result s t) (trace : Verified img dt n masks) :
    ∃ u, program.run i.config.ram KA.cpus t n = some (stop,u) ∧ Result t u masks :=
  executeIn h ok mapped old.space (Allocation.runShape old.reached) pub level beginning trace

end Feature

end M0.Runtime.Reloc
