import M0.Runtime.Kspace.Table.Unlock.Spec
import M0.Code.Project

/-! The release stores x0 and does not modify any register. Only one
byte changes in memory, leaving the descriptor payload untouched. -/
namespace M0.Runtime.Kspace.Table.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s : State} {b : BootConfig} {a pa : PAddr} {k : Kind} {x : BitVec 32}

theorem fenceRun (s : State) (k : Kind) :
    Early.run (entry k) s (fence k) imageBank = some (entry k + 4,s) := by
  cases k <;> kernel_rfl

theorem Ready.ofWord (frame : Slot.Frame b a) (addr : s.regs.get (reg k) = Slot.va a 0)
    (word : Report.Word s.mem (flag b a) 4 x) : Ready b s a k :=
  ⟨frame,addr,Segment.narrow ⟨_,word⟩ (by decide)⟩

theorem flag_nat (frame : Slot.Frame b a) (p : Plan b) :
    (flag b a).toNat = (Slot.pa b a 0).toNat + 4 :=
  Slot.fieldNat (i := 4) (frame.paAligned p 0 (by decide)) (by decide)

theorem flag_high (frame : Slot.Frame b a) (p : Plan b) :
    Input.Tail.apPA.toNat ≤ (flag b a).toNat :=
  Nat.le_trans (frame.afterDataAt p 0 (by decide))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (flag_nat frame p).symm))

theorem post (byte : Has s.mem pa 1) : Post s (released s pa) pa :=
  ⟨rfl,same byte 0,Writes.store ..⟩

end M0.Runtime.Kspace.Table.Unlock
