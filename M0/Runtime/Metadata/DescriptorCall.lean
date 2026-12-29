import M0.Runtime.Metadata.DescriptorReturn
import M0.Runtime.Geometry.PoolCalls
import M0.Runtime.Allocation.Space

/-! From the first instruction after write_log_record to the first
descriptor store. The return of the logger is a separate obligation.
No allocator result, branch choice or execution trace is an input. -/

namespace M0.Runtime
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Pools Geometry FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

namespace Metadata.Descriptor

structure Resume (b : BootConfig) (s : State) : Prop where
  stack : s.regs.get 2 = metaSP
  limit : s.regs.get 18 = b.limit
  start : Report.Word s.mem (Report.metaPA + 16) 8 (trackedStart b)
  fields : Fields b s.mem (descriptorCursor b).tail 0 (highCursor b).tail metaFrame

/-- Only a readable spill slot is needed. The old return address may
already have been overwritten when the logger regains control. -/
theorem resumeOfWords {b : BootConfig} {s : State} (sp : s.regs.get 2 = metaSP)
    (limit : s.regs.get 18 = b.limit)
    (start : Report.Word s.mem (Report.metaPA + 16) 8 (trackedStart b))
    (slot : Has s.mem (Report.metaPA - 8) 8)
    (pub : Report.Allocator b s.mem) (sep : View.separated s.mem) : Resume b s := by
  obtain ⟨lock,active,base,lim,second,high,cursor,last⟩ := pub
  exact ⟨sp,limit,start,slot,wholeWord sep ⟨_,lock⟩,lock,active,base,lim,second,high,cursor,last⟩

/-- Instantiate the resume condition using the words already in the
formatting report, if those words and s2 survive the logging call. -/
theorem resumeOfReport {b : BootConfig} {s : State} {r : RegMap}
    (rep : Report b s) (sep : View.separated s.mem)
    (sp : r.get 2 = metaSP) (saved : r.get 18 = s.regs.get 18) :
    Resume b ⟨r,s.mem⟩ :=
  resumeOfWords sp (saved.trans rep.arguments.2.2.2.2.2.1)
    rep.stack.2.2.1 ⟨_,rep.stack.2.2.2.1⟩ rep.allocator sep

structure AtLoop (b : BootConfig) (before out : State) : Prop where
  stack : out.regs.get 2 = metaSP
  limit : out.regs.get 18 = b.limit
  frames : out.regs.get 19 = Descriptor.frames b
  pages : out.regs.get 9 = Descriptor.pages b
  sentinel : out.regs.get 10 = -1
  physical : out.regs.get 11 = (selectedCursor b).tail
  current : out.regs.get 12 = headPtr (selectedCursor b).tail
  stop : out.regs.get 13 = stopPtr (selectedCursor b).tail b
  writes : WritesFor before.mem out.mem returnPC (descriptorCursor b).tail (highCursor b).tail
    (amount b) (some (selectedCursor b).tail) metaFrame
  fields : Fields b out.mem (remainingLow b).tail 0 (remainingHigh b).tail metaFrame
  gp : out.regs.get 3 = before.regs.get 3
  s0 : out.regs.get 8 = before.regs.get 8

end Metadata.Descriptor

namespace Input
open Metadata.Descriptor

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {s : State}

theorem descriptorCall (h : Suitable i.config) (pre : Resume i.config s) :
    Call i.config (request s.regs i.config) s.mem (descriptorCursor i.config).tail
      (highCursor i.config).tail (amount i.config)
      (some (selectedCursor i.config).tail,Cursors.afterMetadata i.config) metaFrame := by
  have v := i.supported.valid
  have image := (fromInput i (i.validLayout h) (h.room v)).image
  have valid := i.poolValid h
  have req : Batch.Bounded (bytesFor i.config.ram) :=
    ⟨⟨Nat.mul_pos (countBounds v).1 (by decide),Nat.mul_mod_left ..⟩,(sizes v).2.2.2.2⟩
  let a : State := ⟨request s.regs i.config,s.mem⟩
  have ready : Batch.Ready i.config a (Cursors.initial i.config) metaFrame :=
    ⟨pre.fields,pre.stack,Nat.le_trans (Nat.le_trans (show 4096 ≤ devBound by decide)
      platform.compatible.aboveDevices) valid.low.lower,rfl,rfl⟩
  have call := ready.invoke image valid req
  have eq : (Batch.prepare a (bytesFor i.config.ram)).regs = a.regs := by
    change (a.regs.set 10 4096).set 11 (amount i.config) = a.regs
    rw [set_known a.regs 10 4096 rfl,set_known a.regs 11 (amount i.config) rfl]
  rw [eq,i.descriptorStep h] at call
  exact call

theorem descriptorRun (h : Suitable i.config) (pre : Resume i.config s) :
    ∃ k out, 19 ≤ k ∧ k ≤ 22 ∧
      program.run i.config.ram resumePC s k = some (Metadata.Descriptor.loopPC,out) ∧ AtLoop i.config s out := by
  have p := fromInput i (i.validLayout h) (h.room i.supported.valid)
  have start := setup p pre.stack pre.limit pre.start
  obtain ⟨k,t,lo,hi,run,reply,writes,fields⟩ := i.descriptorCall h pre
  have ret : Returns (request s.regs i.config) t.regs (selectedCursor i.config).tail := reply
  have link : jumpPc ((request s.regs i.config).get 1) = Metadata.Descriptor.returnPC := by
    change jumpPc Metadata.Descriptor.returnPC = _
    decide +kernel
  rw [link] at run
  have steps := Allocation.transfer start
    (Allocation.transfer run (Metadata.Descriptor.finish (m := t.mem) p.valid ret))
  refine ⟨3+(k+3),_,by omega,by omega,steps,?_⟩
  exact ⟨ret.stack.trans pre.stack,(ret.saved 18 (by decide)).trans pre.limit,
    ret.saved 19 (by decide),ret.saved 9 (by decide),rfl,ret.data,rfl,rfl,writes,fields,ret.gp,
    ret.saved 8 (by decide)⟩

/-- Subsequent calls may reuse the exact returned memory and both
cursors, including a partially consumed high range. -/
theorem descriptorSequence (h : Suitable i.config) (pre : Resume i.config s)
    (ns : List Nat) (bounded : ∀ n ∈ ns, Batch.Bounded n) :
    ∃ k out, program.run i.config.ram resumePC s k = some (Metadata.Descriptor.loopPC,out) ∧
      AtLoop i.config s out ∧ Batch.Result i.config out (Cursors.afterMetadata i.config)
        ns i.afterDescriptors machine.ram metaFrame := by
  obtain ⟨k,out,_,_,run,last⟩ := i.descriptorRun h pre
  exact ⟨k,out,run,last,i.issueSequenceAt (f := metaFrame) h last.fields last.stack ns bounded⟩

variable [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem descriptorPath (cpu : CPU) {c : MConf} (hc : Mapped.Config (GF := GF) c)
    (h : Suitable i.config) (pre : Resume i.config s) :
    ∃ out : State, Mapped.path (GF := GF) cpu c resumePC (s.own cpu)
      program.rows Metadata.Descriptor.loopPC (out.own cpu) ∧ AtLoop i.config s out := by
  obtain ⟨_,out,_,_,run,last⟩ := i.descriptorRun h pre
  exact ⟨out,program.sound cpu hc i.supported.bank run,last⟩

end Input
end M0.Runtime
