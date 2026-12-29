import M0.Runtime.Metadata.Snapshot.Link

/-! Re-run the transition from a successful borrow to the occupied pool
snapshot. The allocation includes padding past the last descriptor.
A nonzero return and a contended lock both reject this path. -/
namespace Tests.M0.Track
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.Metadata.Borrow
open Allocation (imageBank)
open Report (alloc)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

private def sp := FrameMeta.metaSP
private def slot (n : PAddr) := physical (sp+n)

private def input (base rc lock : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let reg := ((r.set 2 sp).set 18 0x280000000).set 10 rc
  let init := [(trackingPA,0),(trackingStartPA,0),(alloc,0x1234000000000000 ||| lock),
    (alloc+8,1),(alloc+16,0x80400000),(alloc+32,0x104000000),
    (alloc+48,0x80501000),(alloc+56,0x105000000),
    (slot 16,0x80000000),(slot 24,0x100),(slot 32,base),
    (slot 40,0),(slot 48,0),(slot 56,0),(slot 64,0),(slot 72,0),(slot 80,0)]
  init.foldr (fun w => Skip.withEntry w.1 w.2) ⟨reg,[]⟩

private def replay (base rc lock : PAddr) := do
  let (pc,s) ← Early.run returnPC (input base rc lock) Metadata.Track.sites imageBank
  guard (pc == Snapshot.entry)
  let (pc,t) ← Snapshot.lock.run s
  let (pc,u) ← Early.run pc t Snapshot.sites imageBank
  let data ← [trackingPA,trackingStartPA,alloc,slot 40,slot 48,slot 56,slot 64,slot 72,slot 80].mapM
    fun p => Prod.fst <$> access p 8 none u.mem
  return (pc,u.regs.get 11,u.regs.get 24,data)

example : replay 0x104000000 0 0 =
    some (Snapshot.exitPC,0,0,[0x280000000,0x80000000,0x1234000000000000,
      0x104000000,0x104100000,0x80400000,0x80501000,0x104000000,0x105000000]) := by kernel_rfl

example : replay 0x80401000 1 0 = none := by kernel_rfl
example : replay 0x80401000 0 1 = none := by kernel_rfl

end Tests.M0.Track
