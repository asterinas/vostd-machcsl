import M0.Code.Advance
import M0.Runtime.Metadata.Construct.Link

/-! Constructor control flow. The counter starts after a successful
claim. The two branch tests distinguish one and several pages. The
atomic operations themselves are proved in Claim and Fill. -/
namespace Tests.M0.Construct
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.Metadata.Construct
open Allocation (imageBank)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private def args (hi : PAddr) : State :=
  let r : RegMap := fun _ => 0
  ⟨(r.set 11 0x100002000).set 12 hi,[]⟩

example : (Early.run (rv_next% Unused.entry [14]) (args 0x100003001) Unused.align imageBank).map Prod.fst =
    some (rv_next% Unused.entry [17]) := by kernel_rfl

private def afterFirst (hi : PAddr) : State :=
  let r := (((args hi).regs.set 2 Unused.sp).set 5 (Unused.cursor 0x100002000)).set 13 4095
  Borrow.Skip.withEntry (physical Unused.sp) 0 ⟨Fill.result .first r,[]⟩

private def head (hi : PAddr) := do
  let (pc,s) ← Early.run startPC (afterFirst hi) count imageBank
  return (pc,s.regs.get 7,s.regs.get 19,s.regs.get 12)

example : head 0x100003000 = some (ReturnSegment.movePC,0,0x100002000,0x100003000) := by
  kernel_rfl

example : head 0x100005000 = some (morePC,2,0x100002000,0x100003000) := by
  kernel_rfl

private def cursorStep (n : PAddr) := do
  let r : RegMap := fun _ => 0
  let regs := (((r.set 5 4096).set 6 0x100003000).set 7 n).set 28 0x100004000
  let (pc,s) ← Early.run advancePC ⟨regs,[]⟩ advance imageBank
  return (pc,s.regs.get 6,s.regs.get 7)

example : cursorStep 2 = some (loopPC,0x100004000,1) := by kernel_rfl
example : cursorStep 1 = some (leavePC,0x100004000,0) := by kernel_rfl

/- All five monomorphizations load the same limit with different
displacements and materialize distinct vtable addresses. -/
private def relocated (q : SegmentKind) := do
  let s := Borrow.Skip.withEntry Borrow.trackingPA 0x180000000 (args 0x100003000)
  let (checked,t) ← Early.run (Unused.alignPCAt q) s (Unused.validateAt q) imageBank
  let (_,v) ← Early.run (Claim.exitPCAt q .first) t (Fill.prepareAt q .first) imageBank
  return (checked - q.base,t.regs.get 13,v.regs.get 17)

private def kinds : List SegmentKind := [.kernel,.metaPage,.reserved,.unusable,.early]

example : kinds.map relocated =
    kinds.map (fun q => some (94,0x180000000,q.vtable)) := by kernel_rfl

-- A shared or missing table would still be a wrong result after relocation.
example : (kinds.map SegmentKind.vtable).Nodup ∧
    kinds.all (fun q => q.vtable != 0 && q.vtable.toNat % 8 == 0) = true := by
  decide +kernel

end Tests.M0.Construct
