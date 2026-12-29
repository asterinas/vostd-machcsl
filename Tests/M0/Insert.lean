import M0.Code.Advance
import M0.Runtime.FrameAllocator.Probe.Existing.Link
import M0.Runtime.Metadata.Borrow.Skip.Proof

/-! Decode and run the physical-address checks, lookup paths and
the two outcomes of comparing an existing list ID. These are small
branch replays. The atomic claim has a separate MachCSL proof. -/
namespace Tests.M0.Insert
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.FrameAllocator
open Allocation (imageBank)
open Borrow (trackingPA trackingStartPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private def input (lo start limit : PAddr) (k : Nat) : State :=
  let r : RegMap := fun _ => 0
  let r := ((((r.set 2 Insert.sp).set 8 Buddy.set).set 9 (Unused.cursor lo)).set 11 lo)
  let r := (((r.set 12 (BitVec.ofNat 64 k)).set 18 (BitVec.ofNat 64 k)).set 19
    (Buddy.size k)).set 27 Buddy.set
  let stack : Span := ⟨physical Insert.sp,192,fun _ => 0xff⟩
  Borrow.Skip.withEntry trackingStartPA start (Borrow.Skip.withEntry trackingPA limit ⟨r,[stack]⟩)

private def checkMask (lo : PAddr) := do
  let s := input lo 0x80000000 0x100000000 9
  let (pc,t) ← Early.run Insert.testPC s Insert.after imageBank
  return (pc,t.regs.get 9,t.regs.get 11,t.regs.get 12)

example : checkMask 0x80200000 =
    some (Insert.exitPC,Unused.cursor 0x80200000,Borrow.Slot.va 0x80200000 5,-1) := by kernel_rfl

-- Page aligned, but not aligned to the selected order.
example : checkMask 0x80201000 = none := by kernel_rfl

private def peer (lo start limit : PAddr) (k : Nat) (before after : Bool) := do
  let sites := Probe.untilLookup k ++ Resolve.sites before after ++ Probe.status
  let (pc,t) ← Early.run Probe.entry (input lo start limit k) sites imageBank
  let (result,_) ← access (physical Insert.dst) 1 none t.mem
  return (pc,t.regs.get 8,result)

example : peer 0x80200000 0x80000000 0x80400000 0 false false =
    some (Probe.ptrPC,Buddy.buddyVA 0,0) := by kernel_rfl

example : peer 0x80200000 0x80200000 0x80400000 9 true false =
    some (Probe.exitPC,Buddy.buddyVA 9,1) := by kernel_rfl

example : peer 0x80000000 0x80000000 0x80200000 9 false true =
    some (Probe.exitPC,Buddy.buddyVA 9,1) := by kernel_rfl

-- Maximal order bypasses the lookup even without an accessible range.
example : (Early.run Probe.entry (input 0 0 0 31) Probe.maximal imageBank).map Prod.fst =
    some Probe.exitPC := by kernel_rfl

private def compareTag (tag : PAddr) (xs : List Site) := do
  let r : RegMap := fun _ => 0
  let (pc,_) ← Early.run Probe.comparePC ⟨(r.set 11 tag).set 12 3,[]⟩ xs imageBank
  return pc

example : compareTag 2 Probe.Existing.compare = some Probe.exitPC := by kernel_rfl

-- A matching tag reaches the merge branch, outside the push contract.
example : compareTag 3 (Probe.Existing.compare.take 1) =
    some (rv_next% Probe.entry [27]) := by kernel_rfl

end Tests.M0.Insert
