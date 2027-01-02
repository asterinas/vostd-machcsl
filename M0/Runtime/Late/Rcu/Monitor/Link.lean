import M0.Runtime.Late.Rcu.Proof
import M0.Runtime.Late.Rcu.Monitor.Proof

/-! Link the monitor frame, count load, mask initialization and unsigned branch. -/
namespace M0.Runtime.Late.Rcu.Monitor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {sp : PAddr} {n : BitVec 32}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

variable [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K)
include hc a

theorem valid (h : Ready s sp n) :
    (contract (GF := GF) cpu s sp n).Valid phys K cpu c := by
  unfold Binary.Contract.Valid
  dsimp only [contract,commonRows,frameRows,sizeRows,initRows,List.cons_append,List.nil_append]
  have step := a.toAccess
  obtain ⟨ra,s0,_⟩ := savedWrites s sp
  refine Probe.fetchStep hc step (Probe.placed entryPC) (pushFrame h) ?_
  refine Probe.fetchStep hc step (Probe.placed saveRaPC) (mid := saveS0PC)
    (store64 (s := pushed s sp) hc a saveRaPC saveRa 1 168 (slot sp 168)
      (h.slots _ (by decide)) rfl rfl) ?_
  refine Probe.fetchStep hc step (Probe.placed saveS0PC) (mid := saveS1PC)
    (store64 (s := savedRa s sp) hc a saveS0PC saveS0 8 160 (slot sp 160)
      (afterWrite ra (h.slots _ (by decide))) rfl rfl) ?_
  refine Probe.fetchStep hc step (Probe.placed saveS1PC) (mid := moveBufPC)
    (store64 (s := savedS0 s sp) hc a saveS1PC saveS1 9 152 (slot sp 152)
      (afterWrite s0 (afterWrite ra (h.slots _ (by decide)))) rfl rfl) ?_
  refine Probe.fetchStep hc step (Probe.placed moveBufPC) (moveBuffer s sp) ?_
  refine Probe.fetchStep hc step (Probe.placed hiPC) (high (entered s sp)) ?_
  refine Probe.fetchStep hc step (Probe.placed readCountPC)
    (load (s := entered s sp) hc a h.afterSaves) ?_
  refine Probe.fetchStep hc step (Probe.placed roundUpPC) (roundUpStep (entered s sp) n) ?_
  refine Probe.fetchStep hc step (Probe.placed boundPC) (boundStep (entered s sp) n) ?_
  refine Probe.fetchStep hc step (Probe.placed shiftPC) (shiftStep (entered s sp) n) ?_
  let t := sized (entered s sp) n
  refine Probe.fetchStep hc step (Probe.placed zeroFirstPC) (mid := zeroLastPC)
    (store64 (s := t) hc a zeroFirstPC zeroFirst 0 72 (slot sp 72)
      (h.writable _ (by decide)) rfl rfl) ?_
  have w : Writes t.mem (first t sp).mem (phys (slot sp 72)) 8 := Writes.store _ _ _ (t.regs.get 0)
  refine Probe.fetchStep hc step (Probe.placed zeroLastPC) (mid := choosePC)
    (store64 (s := first t sp) hc a zeroLastPC zeroLast 0 96 (slot sp 96)
      (afterWrite w (h.writable _ (by decide))) rfl rfl) ?_
  exact Probe.fetchStep hc step (Probe.placed choosePC) (branchStep s sp n) (Binary.done cpu c _ _)

end M0.Runtime.Late.Rcu.Monitor
