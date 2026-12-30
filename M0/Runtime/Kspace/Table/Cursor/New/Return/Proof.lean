import M0.Runtime.Kspace.Table.Cursor.New.Return.Fields
import M0.Runtime.Metadata.Callee.Pop

/-! Return through the original cursor frame after publishing
106 bytes to the caller. The saved PC and all callee registers
come directly from the 240-byte spill established at entry. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {limit : PAddr} {m n : Memory}

def result (s : State) (r : RegMap) (d : Nat) (limit : PAddr) : State :=
  let t := marked s d limit
  ⟨Callee.Frame.restored sizeBytes r t.regs,t.mem⟩

theorem restoreRun (h : Ready s r d limit) :
    Early.run restorePC (marked s d limit) restore imageBank =
      some (jumpPc (r.get 1),result s r d limit) := by
  have stack : sp d + sizeBytes.signExtend 64 = r.get 2 := by
    rw [sp,show sizeBytes.signExtend 64 = BitVec.ofNat 64 240 from rfl,Stack.plus,
      Nat.sub_add_cancel h.layout.depth,h.caller]
  have saved := restoreSaved h.layout (published h).1 h.saved
  exact Callee.Frame.restore (q := (marked s d limit).regs) (by kernel_rfl) saved h.stack stack rfl

theorem execute (h : Ready s r d limit) :
    Early.run entry s sites imageBank = some (jumpPc (r.get 1),result s r d limit) :=
  Early.run_chain (Early.run_chain (Early.run_chain (copyRun h) (tokenRun h))
    (Early.run_chain (locationRun h) (levelsRun h))) (restoreRun h)

theorem post (h : Ready s r d limit) : Post s (result s r d limit) r d limit := by
  obtain ⟨write,fields,top,cur⟩ := published h
  exact ⟨Callee.Frame.restored_regs sizeBytes r (marked s d limit).regs,rfl,rfl,
    fields,top,cur,fun hit => write.has (h.space hit),write⟩

end M0.Runtime.Kspace.Table.Cursor.New.Return
