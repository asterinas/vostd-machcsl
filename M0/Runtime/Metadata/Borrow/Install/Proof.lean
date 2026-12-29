import M0.Runtime.Metadata.Borrow.Install.Spec
import M0.Runtime.Metadata.Borrow.Pack.Link
import M0.Runtime.Metadata.Borrow.Encode.Link
import M0.Runtime.Metadata.Borrow.Segment.Update
import MachCSL.Binary.Bind

/-! Execute the real call and the SD that follows it. The borrower's
stack and the target PTE can live in different physical RAM windows. -/
namespace M0.Runtime.Metadata.Borrow.Install
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reserve (Level)
open Unwind (rootSP)
open Iris Iris.BI

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {s t u : State} {a pa : PAddr} {bank : RamBank} {l : Level}

theorem storeDecoded (l : Level) : (store l).map Site.instruction =
    [⟨Pack.storePC l,exitPC l,.store .sd 26 10 0⟩] := by
  cases l <;> kernel_rfl

theorem Ready.pack (h : Ready bank s a pa) : Pack.Ready s a :=
  ⟨h.kind,h.page,by rw [h.sp]; unfold Pack.Layout; dsimp only; decide +kernel,h.space⟩

theorem call (h : Ready bank s a pa) (args : Pack.Post s t a l) :
    ∃ u, Early.run Update.fromReprPC t Encode.sites imageBank = some (Pack.storePC l,u) ∧
      Post s u a := by
  have ptr : t.regs.get 2 = rootSP := by rw [args.regs]; exact h.sp
  have ready := Encode.readyAt args.tag args.attrs args.page args.ptr
    (fun hit => args.writes.has (h.space hit)) ptr h.check
  obtain ⟨u,exec,result⟩ := Encode.run ready
  have ret : jumpPc (t.regs.get 1) = Pack.storePC l := by
    rw [args.ret]; cases l <;> decide +kernel
  rw [ret] at exec
  refine ⟨u,exec,result.out,?_,fun hit => result.writes.has (args.writes.has (h.space hit)),
    result.stack.trans ptr,t.mem,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,_root_.or_false,not_or] at hi
    rw [result.keep i hi.2.1 hi.2.2.1 hi.2.2.2,args.regs]
    simp only [Pack.result,RegMap.get,RegMap.set,ite_eq_right hi.1,
      ite_eq_right hi.2.1,ite_eq_right hi.2.2.1]
  · have w := args.writes
    rw [h.sp] at w
    exact w
  have w := result.writes
  rw [Encode.slot,Encode.localSP,ptr] at w
  exact w

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready bank s a pa) (l : Level := .root) :
    (contract (GF := GF) cpu s a pa l).Valid phys K cpu cfg := by
  let word := bytesPointsTo (GF := GF) pa 8 (DFrac.own 1) 0
  have first := Pack.valid cpu hc image access h.pack l
  unfold Binary.Contract.Valid at first ⊢
  dsimp only [Pack.contract,Segment.contract] at first
  dsimp only [contract,rowsAt]
  rw [List.append_assoc]
  refine first.bindFrame word ?_
  intro t args
  have second := Segment.valid (post := fun u => Post s u a)
    cpu hc image access (call h args)
  unfold Binary.Contract.Valid at second
  dsimp only [Segment.contract] at second
  refine second.bindFrame word ?_
  intro u done
  have eq := done.keeps 26 (by decide)
  have run := Segment.Cell.runStore (s := u) (bank := bank) (pa := pa) 0 (storeDecoded l)
    (by rw [eq]; exact h.access) (by rw [eq]; exact h.addr) done.value
  exact Segment.Cell.valid (post := fun v => Post s v a)
    cpu hc covered access ⟨u,run,done⟩

end M0.Runtime.Metadata.Borrow.Install
