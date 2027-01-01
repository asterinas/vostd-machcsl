import M0.Runtime.Kspace.Table.Largest.Spec

/-! A two-word callee frame, with the output triple at an independently
chosen stack location. The return address is outside both write sets. -/
namespace M0.Runtime.Kspace.Table.Largest
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

def slots : Saves := [(13,0),(11,8),(12,16)]
def scratch (d : Nat) := physical (sp d)
def ret (d : Nat) := physical (sp d + 8)

namespace Layout
variable (h : Layout d o)
include h

theorem push : Stack.addr d + (-16) = sp d := by
  have bound := h.room
  have adj : sp d + 16 = Stack.addr d := by
    change Stack.addr (d-16) + BitVec.ofNat 64 16 = _
    rw [Stack.plus,Nat.sub_add_cancel bound]
  rw [← adj,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem localSlot :
    Slots.valid (sp d) ∧ (scratch d).toNat = initStackPA.toNat + (d-16) := by
  obtain ⟨_,_,_,_,_⟩ := h
  exact Slots.slot _ (by omega) (by omega)

theorem returnSlot :
    Slots.valid (sp d + 8) ∧ (ret d).toNat = initStackPA.toNat + (d-16+8) := by
  obtain ⟨_,_,_,_,_⟩ := h
  unfold ret sp
  rw [show (8 : PAddr) = BitVec.ofNat 64 8 by rfl,Stack.plus]
  exact Slots.slot _ (by omega) (by omega)

theorem resultSlot : (physical (Stack.addr o)).toNat = initStackPA.toNat + o :=
  (Slots.slot o h.dest (by have := h.fits; omega)).2

theorem resultArea : Slots.Area o 0 24 slots :=
  Slots.area _ _ _ _ h.dest h.fits (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem write (s : State) (pa va n : PAddr) :
    Writes s.mem (install s.mem (output o pa va n)) (physical (Stack.addr o)) 24 := by
  have step : Writes s.mem (install s.mem (output o pa va n)) (Slots.first o 0) 24 :=
    StackStores.footprint _ _ _ _ h.resultArea.bounds
  rw [show Slots.first o 0 = physical (Stack.addr o) from
    congrArg physical (BitVec.add_zero _)] at step
  exact step

end Layout

end M0.Runtime.Kspace.Table.Largest
