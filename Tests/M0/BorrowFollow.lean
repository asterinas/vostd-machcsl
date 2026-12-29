import M0.Runtime.Metadata.Borrow.Follow.Spec

/-! Run all three existing-pointer branches on a small table tree.
The final LBU observes the valid bit but leaves the full entry intact. -/
namespace Tests.M0.BorrowFollow
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata.Borrow
open Allocation (imageBank)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

private def sp : PAddr := 0xffffffff80239000

private def input (pte : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let r := ((((r.set 2 sp).set 10 0x20084001).set 18 0xffffe00000001000).set
    23 Setup.direct).set 27 Setup.indexMask
  let words := [(physical (sp+88),Setup.ppnMask),(0x80210000,0x20084401),
    (0x80211000,0x20084801),(0x80212008,pte)]
  words.foldr (fun w => Skip.withEntry w.1 w.2) ⟨r,[]⟩

private def replay (pte : PAddr) := do
  let (pc,t) ← Early.run (Follow.entry .root) (input pte)
    (Follow.sites .root ++ Follow.sites .middle ++ Follow.sites .last) imageBank
  let (v,_) ← access 0x80212008 8 none t.mem
  return (pc,t.regs.get 8,v)

example : replay 0 = some ((rv_pc% KA.bootBorrow [139]),0xffff800080212008,0) := by kernel_rfl
example : replay 0x40000ce7 = some ((rv_pc% KA.bootBorrow [444]),0xffff800080212008,0x40000ce7) :=
  by kernel_rfl

end Tests.M0.BorrowFollow
