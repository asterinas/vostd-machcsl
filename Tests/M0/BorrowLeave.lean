import M0.Runtime.Metadata.Borrow.Leave.Link

/-! Return through a relocated frame. Check both the word-sized
preemption update and the narrower lock release, preserving sentinel
bytes above each word. Guard.disabled supplies the CSR prefix. -/
namespace Tests.M0.BorrowLeave
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata.Borrow
open Allocation (imageBank)

set_option maxRecDepth 65536
set_option maxHeartbeats 3300000

private def sp : PAddr := 0xffffffff80238000
private def gp : PAddr := 0xffffffff80239000
private def saved : RegMap := fun i => BitVec.ofNat 64 (100 + i.toNat)

private def start (n : PAddr) : State :=
  let blank : RegMap := fun _ => 0
  let r := (blank.set 2 sp).set 3 gp
  let regs := (saved.set 1 returnPC).set 2 sp
  let words := [(physical (sp+8),Acquire.table),(Acquire.lockPA,0xfaceface00000001),
    (physical (gp + (KA.preemptInfo - KA.cpuLocal)),0xfeedfeed00000000 ||| n)] ++
    (assignments regs callee).map (fun p => (physical p.1,p.2))
  words.foldr (fun w => Skip.withEntry w.1 w.2) ⟨r,[]⟩

private def replay (n : PAddr) := do
  let (pc,t) ← Early.run Leaf.done (start n) Unlock.sites imageBank
  guard (pc == Guard.releasePC)
  let (pc,u) ← Early.run (pc+8) (t.set 10 0) (Guard.bodyAt .leave) imageBank
  let (pc,v) ← Early.run pc u Restore.sites imageBank
  let (lock,_) ← access Acquire.lockPA 8 none v.mem
  let (count,_) ← access (physical (gp + (KA.preemptInfo - KA.cpuLocal))) 8 none v.mem
  return (pc,v.regs.get 2,v.regs.get 10,v.regs.get 8,v.regs.get 27,lock,count)

example : replay 1 =
    some (returnPC,sp+224,0,108,127,0xfaceface00000000,0xfeedfeed00000000) := by kernel_rfl

example : replay 0 =
    some (returnPC,sp+224,0,108,127,0xfaceface00000000,0xfeedfeedffffffff) := by kernel_rfl

end Tests.M0.BorrowLeave
