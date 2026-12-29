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

variable {s t : State} {lo hi : PAddr}

theorem Built.setupRun (h : Built s t) :
    Early.run setupPC (t.set 9 0) setupSites imageBank =
      some (shiftPC,⟨prepared (t.regs.set 9 0),t.mem⟩) := by
  unfold State.set
  rw [h.regs]
  kernel_rfl

theorem Built.callRun (h : Built s t) :
    Early.run formatPC ⟨FrameMeta.acquired t.regs,Metadata.acquire t.mem⟩ formatSites imageBank =
      some (KA.fmtWrite,target t) := by
  unfold target
  rw [h.regs]
  kernel_rfl

theorem Built.enter (h : Built s t) : Entered (target t).regs := by
  unfold target
  rw [h.regs]
  constructor <;> kernel_rfl

private theorem changed (r : RegMap) (k : BitVec 5)
    (different : k ∉ [1,2,8,9,10,11,12,13,14]) :
    (fmtRegs (assembly r)).get k = r.get k := by
  let a := FrameMeta.acquired (assembly r)
  let b := ((a.set 10 (KA.serialPort+2)).set 11 (formatPC+4+0x1d000)).set 12 (formatPC+8+0x1a000)
  let c := ((b.set 11 (KA.roStart+0x3798)).set 12 (KA.roStart+0xaec)).set 13 (stack+40)
  have eq : fmtRegs (assembly r) =
      (c.set 1 (formatPC+22+0x16000)).set 1 (KA.writeLog+0xe4) := by
    dsimp only [a,b,c]
    kernel_rfl
  rw [eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at different
  obtain ⟨i,j,k₀,l,m,n,o,p,q⟩ := different
  simp only [a,b,c,FrameMeta.acquired,prepared,FrameMeta.locked,assembly,setup,selected,built,RegMap.get,RegMap.set,
    ite_eq_right i,ite_eq_right j,ite_eq_right k₀,ite_eq_right l,ite_eq_right m,ite_eq_right n,
    ite_eq_right o,ite_eq_right p,ite_eq_right q]

private theorem after {p : PAddr} {k : Nat} {x : BitVec (8*k)}
    (old : Word t.mem p k x) (h : apart Rust.serialPA 4 p k := by decide +kernel) :
    Word (target t).mem p k x := other old h _

theorem Built.post (h : Built s t) (ready : Ready s lo hi) : Post s (target t) lo hi := by
  refine ⟨h.enter,?_,fun hit => (h.writes.has (ready.space hit)).put _ _ _,
    ⟨after h.saved.link,after h.saved.s0,after h.saved.s1⟩,
    ⟨after h.args.level,after h.args.present,after h.args.empty,after h.args.payload,
      after h.args.first,after h.args.levelFmt,after h.args.second,after h.args.nameFmt,
      after h.args.third,after h.args.dataFmt⟩,
    ?_,same ⟨_,h.port⟩ _,t.mem,h.writes,rfl⟩
  · intro k diff
    unfold target
    rw [h.regs]
    exact changed _ _ diff
  have clear {a : PAddr} {n : Nat} {x : BitVec (8*n)} (old : Word s.mem a n x)
      (h₁ : apart (physical stack) 112 a n := by decide +kernel)
      (h₂ : apart Rust.serialPA 4 a n := by decide +kernel) : Word (target t).mem a n x :=
    after (h.writes.keep old h₁) h₂
  have f := ready.fields
  exact ⟨⟨clear f.lo,clear f.hi⟩,clear f.enabled,clear f.zero,clear f.format,clear f.args,
    clear f.modulePtr,clear f.moduleLen,clear f.filePtr,clear f.fileLen,clear f.line,
    clear f.level,clear f.value,clear f.display⟩

end M0.Runtime.FrameAllocator.WriteLog
