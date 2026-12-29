import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.WriteLog.Assemble

/-! The CSR and atomic paths neither move the frame nor change the
captured parameters. The actual call registers use this instance's SP. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000
open FrameMeta (fmtRegs prepared formatSites setupSites)

def target (s : State) : State := ⟨fmtRegs s.regs,Metadata.acquire s.mem⟩

variable {d : Place} {s t : State} {lo hi : PAddr}

theorem Built.setupRun (h : Built d s t) :
    Early.run setupPC (t.set 9 0) setupSites imageBank =
      some (shiftPC,⟨prepared (t.regs.set 9 0),t.mem⟩) := by
  unfold State.set
  rw [h.regs]
  kernel_rfl

theorem Built.callRun (h : Built d s t) :
    Early.run formatPC ⟨FrameMeta.acquired t.regs,Metadata.acquire t.mem⟩ formatSites imageBank =
      some (KA.fmtWrite,target t) := by
  unfold target
  rw [h.regs]
  kernel_rfl

theorem Built.enter (h : Built d s t) : Entered (target t).regs d := by
  unfold target
  rw [h.regs]
  constructor <;> cases d <;> kernel_rfl

private theorem changed (d : Place) (r : RegMap) (k : BitVec 5)
    (different : k ∉ [1,2,8,9,10,11,12,13,14]) :
    (fmtRegs (assembly d r)).get k = r.get k := by
  let a := FrameMeta.acquired (assembly d r)
  let w := (a.set 10 (KA.serialPort+2)).set 11 (PcRel.upper (rv_next% formatPC [1]) FrameMeta.logWriter)
  let b := w.set 12 (PcRel.upper (rv_next% formatPC [2]) FrameMeta.logFormat)
  let c := ((b.set 11 FrameMeta.logWriter).set 12 FrameMeta.logFormat).set 13 (d.stack+40)
  have eq : fmtRegs (assembly d r) =
      (c.set 1 (PcRel.upper (rv_next% formatPC [6]) KA.fmtWrite)).set 1 (rv_pc% KA.writeLog [75]) := by
    dsimp only [a,w,b,c]
    cases d <;> kernel_rfl
  rw [eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at different
  obtain ⟨i,j,k₀,l,m,n,o,p,q⟩ := different
  simp only [a,w,b,c,FrameMeta.acquired,prepared,FrameMeta.locked,assembly,setup,selected,built,RegMap.get,RegMap.set,
    ite_eq_right i,ite_eq_right j,ite_eq_right k₀,ite_eq_right l,ite_eq_right m,ite_eq_right n,
    ite_eq_right o,ite_eq_right p,ite_eq_right q]

private theorem after {p : PAddr} {k : Nat} {x : BitVec (8*k)}
    (old : Word t.mem p k x) (h : apart Rust.serialPA 4 p k := by decide +kernel) :
    Word (target t).mem p k x := other old h _

theorem Built.post (h : Built d s t) (ready : Ready s lo hi d) : Post s (target t) lo hi d := by
  have lift {a : PAddr} {n : Nat} {x : BitVec (8*n)} (old : Word t.mem a n x)
      (sep : apart Rust.serialPA 4 a n := by cases d <;> decide +kernel) :
      Word (target t).mem a n x := after old sep
  refine ⟨h.enter,?_,fun hit => (h.writes.has (ready.space hit)).put _ _ _,
    ⟨lift h.saved.link,lift h.saved.s0,lift h.saved.s1⟩,
    ⟨lift h.args.level,lift h.args.present,lift h.args.empty,lift h.args.payload,
      lift h.args.first,lift h.args.levelFmt,lift h.args.second,lift h.args.nameFmt,
      lift h.args.third,lift h.args.dataFmt⟩,
    ?_,same ⟨_,h.port⟩ _,t.mem,h.writes,rfl⟩
  · intro k diff
    unfold target
    rw [h.regs]
    exact changed d _ _ diff
  have clear {a : PAddr} {n : Nat} {x : BitVec (8*n)} (old : Word s.mem a n x)
      (h₁ : apart (physical d.stack) 112 a n := by decide +kernel)
      (h₂ : apart Rust.serialPA 4 a n := by decide +kernel) : Word (target t).mem a n x :=
    after (h.writes.keep old h₁) h₂
  cases d
  · have f := ready.fields
    exact ⟨⟨clear f.lo,clear f.hi⟩,clear f.enabled,clear f.zero,clear f.format,clear f.args,
      clear f.modulePtr,clear f.moduleLen,clear f.filePtr,clear f.fileLen,clear f.line,
      clear f.level,clear f.value,clear f.display⟩
  have f := ready.fields
  exact ⟨clear f.enabled,clear f.zero,clear f.format,clear f.args,clear f.level⟩

end M0.Runtime.FrameAllocator.WriteLog
