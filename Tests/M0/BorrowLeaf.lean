import M0.Runtime.Metadata.Borrow.Leaf.Spec

/-! Execute the leaf call from an independent stack, including the
physical SD, the two ISA policies, and both loop exits. -/
namespace Tests.M0.BorrowLeaf
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata.Borrow
open Allocation (imageBank)

set_option maxRecDepth 65536
set_option maxHeartbeats 4600000

private def sp : PAddr := 0xffffffff80239000
private def cursor : PAddr := 0xffff800080210318
private def base : PAddr := 0x100000000

private def input (i n isa status : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let r := ((((r.set 2 sp).set 8 cursor).set 19 (i <<< 12)).set 20 i).set 24 base
  let words := [(physical cursor,0),(physical (sp+16),Setup.leafFlags),(physical (sp+48),n),
    (physical (KA.isaExtensions+8),isa),(physical (KA.isaExtensions+16),status)]
  words.foldr (fun w => Skip.withEntry w.1 w.2)
    ⟨r,[⟨physical (sp+(-16)),16,fun _ => 0xff⟩,⟨physical (sp+104),16,fun _ => 0xff⟩]⟩

private def replay (i n isa : PAddr) (ad : Bool) (status : PAddr := 2) := do
  let (pc,t) ← Early.run Leaf.entry (input i n isa status)
    (Leaf.args ++ PageEntry.sites ad ++ Leaf.store ++ Leaf.test) imageBank
  let (pte,_) ← access (physical cursor) 8 none t.mem
  return (pc,t.regs.get 20,t.regs.get 2,pte)

example : replay 1 4 0 false = some ((rv_pc% KA.bootBorrow [151]),2,sp,0x40000427) := by kernel_rfl
example : replay 3 4 0x10000000 true = some ((rv_pc% KA.bootBorrow [457]),4,sp,0x40000ce7) := by kernel_rfl
example : replay 0 4 0 true = none := by kernel_rfl
example : replay 0 4 0 false 0 = none := by kernel_rfl

end Tests.M0.BorrowLeaf
