import M0.Runtime.FrameAllocator.Split.Link
import M0.Runtime.FrameAllocator.Choose.Link
import M0.Runtime.FrameAllocator.Lock.Link
import M0.Runtime.FrameAllocator.Chunk.Arithmetic

/-! Execute the address and size branches using independent expected
orders, including order 31 and zero address. Also check that a held
lock can only bypass acquisition on a subsequent iteration. -/
namespace Tests.M0.Buddy
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Allocation
open M0.Runtime.FrameAllocator M0.Runtime.Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

-- Put the size after the pool with another global in the gap. The
-- aggregate is still accessible and the intervening bytes stay excluded.
private def reversed : Memory :=
  [⟨0x1000,buddyPoolBytes,fun _ => 0⟩,⟨0x1500,8,fun _ => 0xff⟩,⟨0x1600,8,fun _ => 0⟩]

example : Report.Word reversed 0x1408 8 0 ∧ ¬ Buddy.inside 0x1500 8 0x1600 0x1000 := by
  have count : Report.Word reversed 0x1600 8 0 := by unfold Report.Word; kernel_rfl
  have lists : Report.Word reversed 0x1000 buddyPoolBytes 0 := by unfold Report.Word; kernel_rfl
  exact ⟨Buddy.clearAt (by decide +kernel) count lists (by decide +kernel),by decide +kernel⟩

private def memory : Memory :=
  [⟨physical Add.sp,128,fun _ => 0xff⟩,
   ⟨physical Buddy.factorVA,8,write (fun _ => 0) 0 8 Buddy.factor⟩,
   ⟨physical Buddy.tableVA,64,write (fun _ => 0) 0 64 Buddy.tableBytes⟩]

private def input (lo bytes : PAddr) : State :=
  let r : RegMap := fun _ => 0
  ⟨((((r.set 2 Add.sp).set 8 bytes).set 9 lo).set 11 lo),memory⟩

private def check (lo bytes order : PAddr) (byAddress : Bool) : Bool :=
  let path := Split.sites ++ Choose.check ++ (if lo == 0 then Choose.zero else Choose.hash) ++
    Choose.spread ++ Choose.count ++ Choose.orders ++ Choose.test ++
    (if byAddress then [] else Choose.move)
  match Early.run Split.entry (input lo bytes) path imageBank with
  | none => false
  | some (pc,t) => pc == Lock.entry && t.regs.get 12 == order && t.regs.get 11 == lo &&
    t.regs.get 8 == bytes && t.regs.get 19 == 2 && t.regs.get 9 == Buddy.set

example : check 0x80000000 0x200000 9 false = true ∧
    check 0x80401000 0x200000 0 true = true ∧
    check 0 0x38000 5 false = true ∧
    check 0x80000000000 0x80000000000 31 false = true := by decide +kernel

example : (Early.run Split.entry (input 0x80000001 4096) Split.sites imageBank).isNone = true ∧
    (Early.run Split.entry (input 0x80000000 4095) Split.sites imageBank).isNone = true ∧
    (Early.run Split.entry (input 0x80000000 0) Split.sites imageBank).isNone = true :=
  by decide +kernel

private def branch (first : Bool) (value : BitVec 32) : Bool :=
  let r : RegMap := fun _ => 0
  let lock := buddyLockPA
  let regs := ((r.set 19 (if first then 2 else 0)).set 20 1).set 22 Buddy.lock
  let s : State := ⟨regs,[⟨lock,4,write (fun _ => 0) 0 4 value⟩]⟩
  match Early.run Lock.entry s Lock.check imageBank with
  | none => false
  | some (pc,t) =>
    if pc == Lock.exitPC then !first else
    pc == Lock.csrPC && ((M0.Runtime.Atomic.lockUpdate Buddy.lock Lock.amoPC Lock.amo 13 22 20).run t).isSome

example : branch true 0 = true ∧ branch true 1 = false ∧ branch false 1 = true :=
  by decide +kernel

-- A 28-page remainder splits at all three block boundaries.
example : Chunk.length 0x80400000 0x1c000 = 0x10000 ∧
    Chunk.following 0x80400000 0x1c000 = 0x80410000 ∧
    Chunk.rest 0x80400000 0x1c000 = 0xc000 ∧
    Chunk.length 0x80410000 0xc000 = 0x8000 ∧
    Chunk.rest 0x80418000 0x4000 = 0 := by decide +kernel

end Tests.M0.Buddy
