import M0.Runtime.FrameAllocator.Lock.Spec
import M0.Runtime.FrameAllocator.Choose.Lookup
import M0.Runtime.AtomicAmo

/-! The unlocked word has value zero in all four bytes. Therefore
the acquire instruction sets the low byte and bypasses the spin loop. -/
namespace M0.Runtime.FrameAllocator.Lock
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1250000

variable {s : State} {lo bytes : PAddr} {first : Bool}

def checked (s : State) (first : Bool) :=
  (s.set 10 (if first then 2 else 0)).set 13 2
def disabled (s : State) := (checked s true).set 10 0
def taken (s : State) : State := ⟨(disabled s).regs.set 13 0,put buddyLockPA 4 1 s.mem⟩
def held (s : State) := ((taken s).set 13 0).set 19 0

theorem checkRun (h : Ready s first lo bytes) :
    Early.run entry s check imageBank =
      some ((if first then csrPC else exitPC),checked s first) := by
  have eq : s.set 19 (if first then 2 else 0) = s := by
    unfold State.set
    rw [set_known _ _ _ h.loop.flag]
  rw [← eq]
  cases first <;> rfl

theorem acquired (h : Ready s true lo bytes) :
    (M0.Runtime.Atomic.lockUpdate Buddy.lock amoPC amo 13 22 20).run (disabled s) =
      some (testPC,taken s) := by
  have yes : (M0.Runtime.Atomic.lockUpdate Buddy.lock amoPC amo 13 22 20).accept (disabled s).regs =
      true := by
    change (s.regs.get 22 == Buddy.lock && s.regs.get 20 == 1) = true
    rw [h.loop.lock,h.loop.one]
    rfl
  unfold M0.Runtime.Atomic.Update.run
  rw [ite_eq_left yes]
  change (access buddyLockPA 4 (some 1) s.mem).bind _ = _
  rw [write_ok (show Word s.mem buddyLockPA 4 0 from h.prior)]
  rfl

theorem afterRun (s : State) :
    Early.run testPC (taken s) after imageBank = some (exitPC,held s) := by kernel_rfl

theorem acquiredPost (h : Ready s true lo bytes) : Post s (held s) true lo bytes :=
  ⟨⟨⟨h.loop.sp,h.loop.gp,h.loop.size,h.loop.set,h.loop.sum,rfl,h.loop.one,h.loop.bias,
    h.loop.lock,h.loop.ones,h.loop.twos,h.loop.fours,h.loop.factor⟩,h.loop.arg⟩,h.index,
   same ⟨_,h.prior⟩ 1,Writes.store _ _ _ _,by simp⟩

theorem bypassPost (h : Ready s false lo bytes) : Post s (checked s false) false lo bytes :=
  ⟨Choose.scratch (Choose.scratch h.loop),h.index,h.prior,.refl _ _ _,fun _ => rfl⟩

end M0.Runtime.FrameAllocator.Lock
