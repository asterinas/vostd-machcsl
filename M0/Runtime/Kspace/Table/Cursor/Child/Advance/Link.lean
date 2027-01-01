import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Proof

/-! The single-byte release targets the retained parent's mapped
descriptor. The returned child pointer remains in s6 on re-entry. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a child word old limit source lo hi : PAddr}
    {d i : Nat} {l : BitVec 8} {rank : PAddr}

def reentered (b : BootConfig) (s : State) (a child rank : PAddr) :=
  advanced (Unlock.released (shifted (accepted s a) child) (Unlock.flag b a)) rank child

theorem post (h : Ready b s a child rank d) :
    Post b s (reentered b s a child rank) a child := by
  refine ⟨rfl,rfl,rfl,?_,same h.byte 0,Writes.store ..⟩
  intro k leave
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at leave
  obtain ⟨j,k',l,m,n⟩ := leave
  simp only [reentered,advanced,Unlock.released,shifted,accepted,State.set,RegMap.get,RegMap.set,
    ite_eq_right j,ite_eq_right k',ite_eq_right l,ite_eq_right m,ite_eq_right n]

theorem keepBias (h : Ready b s a child rank d) (p : Plan b) (layout : New.Layout d) :
    PadIntegral.Read imageBank (Unlock.released (shifted (accepted s a) child) (Unlock.flag b a)).mem
      (New.sp d + 24) 8 New.descriptorBias := by
  have hi := Lock.high p h.parent
  have dep := layout.depth
  have upper := layout.room.upper
  have off : (physical (New.sp d + 24)).toNat = initStackPA.toNat + (d-240+24) :=
    (layout.slot 24).2
  refine ⟨h.bias.1,(post h).edit.keep h.bias.2 (.inr ?_)⟩
  change _ ≤ (Lock.field b a).toNat
  omega

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a child rank d) (layout : New.Layout d) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg afterPC
      (s.own cpu) releaseRows Find.entry ((reentered b s a child rank).own cpu) := by
  let ready := shifted (accepted s a) child
  have access := Tree.access cpu hc b rsw
  have head := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (Early.run_chain (successRun h) (offsetRun (s := accepted s a) (child := child) h.value))
  have dyn := Slot.field (rsw := rsw) cpu hc p cov ram h.parent (j := 0) (i := 4) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have store := Fill.storeAt (s := ready) cpu hc access .sb dyn unlockPC release 22 0 4 0
    rfl rfl h.byte rfl (by decide +kernel)
  have endAt : release.npc unlockPC = loopPC := by kernel_rfl
  rw [endAt] at store
  have tail := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (loopRun (s := Unlock.released ready (Unlock.flag b a)) (d := d) (child := child)
      h.stack h.current h.low h.value (keepBias h p layout) rfl h.aligned)
  exact (head.append store).append tail

theorem valid (h : Ready b s a child rank d) (layout : New.Layout d) :
    (contract (GF := GF) cpu b s a child).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (run cpu hc image p cov ram h layout).consequence .rfl
  iintro H
  iexists reentered b s a child rank
  iframe H
  ipureintro
  exact post h

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
