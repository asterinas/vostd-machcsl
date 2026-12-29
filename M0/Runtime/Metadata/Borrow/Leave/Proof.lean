import M0.Runtime.Metadata.Borrow.Leave.Spec
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Unlock.Link
import M0.Runtime.Metadata.Borrow.Restore.Link
import MachCSL.Binary.Bind

/-! Carry the saved frame through both updates, and cancel the two
32-bit counter changes even when the increment wraps. -/
namespace M0.Runtime.Metadata.Borrow.Leave
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Report (Word)
open FrameMeta (metaSP)
open Unwind (rootSP)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {r : RegMap} {n : BitVec 32} {s t u v : State}

theorem Ready.unlock (h : Ready r n s) : Unlock.Ready s Acquire.table := by
  refine ⟨?_,by decide +kernel,h.held⟩
  rw [h.sp]; exact h.table

theorem Ready.guard (h : Ready r n s) (drop : Unlock.Post s t Acquire.table) :
    Guard.Ready (n+1) t := by
  have gp : t.regs.get 3 = KA.cpuLocal := drop.gp.trans h.gp
  constructor
  · rw [Guard.counter,gp]; decide +kernel
  rw [Guard.counter,gp]
  exact drop.writes.keep h.count (by decide +kernel)

theorem counter (n : BitVec 32) : Guard.changed .leave (n+1) = n := by
  rw [Guard.changed,BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem writes (h : Ready r n s) (drop : Unlock.Post s t Acquire.table)
    (decr : Guard.PostAt .leave (n+1) t u) :
    Writes t.mem u.mem preemptPA 4 ∧ Word u.mem preemptPA 4 n := by
  have change := decr.writes
  have value := decr.updated
  have gp : t.regs.get 3 = KA.cpuLocal := drop.gp.trans h.gp
  rw [counter] at value
  rw [Guard.counter,gp] at change value
  exact ⟨change,value⟩

theorem Ready.restore (h : Ready r n s) (drop : Unlock.Post s t Acquire.table)
    (decr : Guard.PostAt .leave (n+1) t u) :
    Restore.Ready (called r) u := by
  have change := (writes h drop decr).1
  have sp : u.regs.get 2 = rootSP := by rw [decr.regs]; exact drop.sp.trans h.sp
  refine ⟨?_,?_⟩
  · rw [sp]
    change rootSP = r.get 2 + (-224)
    rw [h.ptr]; rfl
  intro item hi
  have old := h.saved item hi
  rw [sp]
  have sep : callee.all (fun k =>
      let a := physical (rootSP+k.2.signExtend 64)
      decide (apart (Unlock.lock Acquire.table) 1 a 8 ∧ apart preemptPA 4 a 8)) = true :=
    by decide +kernel
  obtain ⟨lock,guard⟩ := of_decide_eq_true (List.all_eq_true.mp sep item hi)
  exact ⟨old.1,change.keep (drop.writes.keep old.2 lock) guard⟩

theorem postOf (h : Ready r n s) (drop : Unlock.Post s t Acquire.table)
    (decr : Guard.PostAt .leave (n+1) t u) (pop : Restore.Post (called r) u v) :
    Post r n s v := by
  obtain ⟨spill,count⟩ := writes h drop decr
  rw [← pop.mem] at spill count
  refine ⟨pop.saved (1,216) (by decide +kernel),pop.stack,pop.saved,?_,?_,
    spill.keep drop.released (by decide +kernel),count,t.mem,drop.writes,spill⟩
  · unfold bootGP
    rw [pop.gp,decr.regs]
    exact drop.gp.trans h.gp
  rw [pop.value,decr.regs]
  exact drop.zero

open Iris Iris.BI Iris.ProofMode

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r n s) :
    (contract (GF := GF) cpu r n s).Valid phys K cpu cfg := by
  have first := Unlock.valid cpu hc bank access h.unlock
  unfold Binary.Contract.Valid at first ⊢
  dsimp only [Unlock.contract,Segment.contract] at first
  dsimp only [contract,rows]
  rw [List.append_assoc]
  refine first.bind ?_
  intro t drop
  have second := Guard.validWith cpu hc bank access .leave (h.guard drop)
  have ret : jumpPc (t.regs.get 1) = Unlock.restoredPC := by rw [drop.ret]; decide +kernel
  unfold Binary.Contract.Valid at second
  dsimp only [Guard.contractAt] at second
  rw [ret] at second
  refine second.bind ?_
  intro u decr
  have last := Restore.valid cpu hc bank access (h.restore drop decr)
  have ra : jumpPc ((called r).get 1) = Borrow.returnPC := by
    change jumpPc Borrow.returnPC = _
    decide +kernel
  unfold Binary.Contract.Valid at last
  dsimp only [Restore.contract,Segment.contract] at last
  rw [ra] at last
  apply last.consequence .rfl
  iintro ⟨%v,%pop,Hv⟩
  iexists v
  iframe Hv
  ipureintro
  exact postOf h drop decr pop

end M0.Runtime.Metadata.Borrow.Leave
