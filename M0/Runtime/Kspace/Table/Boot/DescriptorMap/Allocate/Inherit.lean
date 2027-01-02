import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Carry

/-! When the newly allocated level-two node is empty, the loop skips
locking and saves its existing guard. The revalidation repeats the PTE
load before the same indirect allocator call. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Cursor.Child
variable {l : BitVec 8} {rank order : PAddr}

def saveRows := (((code save ++ aliveRows) ++ code retry) ++ code check) ++ dispatchRows
def inheritRows := saveRows ++ AllocEntry.decisionRows

def parked (s : State) (a : PAddr) (d : Nat) : State :=
  ⟨s.regs,put (physical (refPtr d)) 8 (Slot.va a 0) s.mem⟩

variable {active : PAddr}
variable (h : Survey img b owner s t active a old word l order d source lo hi xs true)
    (layout : Cursor.New.Layout d)
include h layout

theorem park :
    Early.run savePC t save imageBank = some (alivePC,parked t a d) := by
  have slot := layout.slot 128
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := Cursor.New.sp d + 128) slot.1.1
    (h.space slot.1.2) (Slot.va a 0) (by exact congrArg (· + 128) h.stack) (by exact h.descriptor)]
  rfl

theorem guarded (p : Plan b) :
    GuardedAt b t (parked t a d) a l 1 d source hi (slotAt 21 lo) := by
  have slot := layout.slot 128
  have off := refAt layout
  have dep := layout.depth
  have upper := layout.room.upper
  have bound : (physical (refPtr d)).toNat + 8 ≤ initStackPA.toNat + initStackSize := by omega
  have write : Writes t.mem (parked t a d).mem (physical (refPtr d)) 8 := Writes.store ..
  have after := Nat.le_trans Cursor.Dfs.Root.stackBelow (h.held.frame.afterDataAt p 0 (by decide))
  obtain ⟨idx,rank⟩ := h.missing rfl
  exact ⟨h.held.keep p write bound,h.stack,idx,h.descriptor,
    ⟨slot.1.1,Allocation.same (h.space slot.1.2) (Slot.va a 0)⟩,
    keepArgs layout h.locals write (.inl (by omega)),fun ok => write.has (h.space ok),
    write.keep h.count (.inl (by omega)),⟨_,.inl rfl,write⟩,fun _ _ => rfl,rank⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem inherited (deep : 384 ≤ d) (node : l ≠ 1) (region : Memset.Region b.ram a 4096) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg savePC
      iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) inheritRows AllocEntry.allocatePC
      iprop(u.own cpu ∗ block a 4096 (fun _ => 0)) ∧
      Allocate.Request b t u a l 1 d source hi (slotAt 21 lo) := by
  let y := parked t a d
  have access := Tree.access cpu hc b rsw
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (park h layout)
  have guard := guarded h layout p
  have flag := AllocEntry.loadField (rsw := rsw) (s := y) 2 cpu hc p cov ram h.held.frame
    alivePC alive 22 10 guard.slotPtr guard.lock.alive
  have addr := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (addressRunAt guard (slotAtLt 21 lo))
  have read := Table.Enter.lendPath cpu hc access ram (checkRun region (slotAtLt 21 lo) y)
  have send := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (dispatchAt layout guard)
  let c := Cursor.Child.dispatched y a d (slotAt 21 lo) source
  have sent : SentAt b t c a l 1 d source hi (slotAt 21 lo) := ⟨layout,_,guard,rfl⟩
  have call := sent.indirect p (by omega)
  have enter := AllocEntry.decision (rsw := rsw) cpu hc image p cov ram call node rfl
  exact ⟨_,(((((first.append flag).append addr).frame _).append read).append (send.frame _)).append
    (enter.frame _),slotAtLt _ _,c,sent,call,rfl⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
