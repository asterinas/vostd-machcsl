import M0.Runtime.Metadata.Borrow.Install.Link

/-! Replay the SH, pointer encoder and final SD at each inlined call.
The child can be above 4 GiB. A bad address must leave this path before
the SD, even if the destination entry itself is accessible. -/
namespace Tests.M0.BorrowInstall
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata.Borrow
open Allocation (imageBank)
open Reserve (Level)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

private def sp : PAddr := 0xffffffff80239000
private def cursor : PAddr := 0xffff800080201e00

private def input (a : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let regs := (((r.set 2 sp).set 25 1).set 26 cursor).set 27 a
  Skip.withEntry (physical cursor) 0 ⟨regs,[⟨physical (sp+(-16)),136,fun _ => 0xff⟩]⟩

private def replay (l : Level) (a : PAddr) := do
  let (pc,s) ← Early.run (Commit.returnPC l) (input a)
    (Pack.sites l ++ Encode.sites ++ Install.store l) imageBank
  let (v,_) ← access (physical cursor) 8 none s.mem
  return (pc,s.regs.get 2,v)

example (l : Level) : replay l 0x100001000 =
    some (Install.exitPC l,sp,0x40000401) := by cases l <;> kernel_rfl

example : replay .root 0x80460001 = none := by kernel_rfl

end Tests.M0.BorrowInstall
