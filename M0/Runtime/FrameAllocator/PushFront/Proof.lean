import M0.Runtime.FrameAllocator.PushFront.Result
import M0.Runtime.Metadata.Callee.Pop

/-! Restore the caller's original 192-byte activation and return to
the chunk splitter with the list and descriptor contents retained. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat}
    {assigned : Bool} {id total : PAddr}

def returnedState (r : RegMap) (u : State) : State :=
  ⟨Callee.Frame.restored 192 r u.regs,u.mem⟩

theorem popDecoded : pop.map Site.instruction = Callee.Frame.restoreOps 192 popPC := by kernel_rfl

theorem restoreRun (l : Layout b lo k) (ready : Ready b r s lo k assigned id total)
    (h : Tagged b r s t lo k id total) :
    Early.run popPC (counted b lo k id total t) pop imageBank =
      some (exitPC,returnedState r (counted b lo k id total t)) := by
  have saved := (effect l h).saved l ready.saved
  have sp : (counted b lo k id total t).regs.get 2 = Insert.sp := h.ready.sp
  exact Callee.Frame.restore popDecoded saved sp (by rw [ready.stack]; decide +kernel)
    (by rw [ready.ret]; decide +kernel)

theorem postOf (l : Layout b lo k) (ready : Ready b r s lo k assigned id total)
    (h : Tagged b r s t lo k id total) :
    Post b r s (returnedState r (counted b lo k id total t)) lo k id total := by
  have restore := Callee.Frame.restored_regs 192 r (counted b lo k id total t).regs
  have edit := effect l h
  exact ⟨restore,(restore 2 (by decide)).trans ready.stack,h.ready.gp,
    fun hit => edit.has (ready.space hit),singleton l h,edit⟩

end M0.Runtime.FrameAllocator.PushFront
