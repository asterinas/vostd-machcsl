import M0.Runtime.Metadata.Borrow.Lookup.Code
import M0.Runtime.Metadata.Borrow.Skip.Proof

/-! Relocate both the explicit stack and the closure. The descriptor
buffer may be above 4 GiB even though the pointers are in the image. -/
namespace Tests.M0.BorrowCapture
open MachCSL _root_.M0 M0.Early M0.Runtime
open M0.Runtime.Metadata.Borrow
open Allocation (imageBank)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def sp : PAddr := 0xffffffff80239000
private def env := sp + 0x200
private def entry := Metadata.Borrow.Publish.exitPC

private def args (n : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let r := (((r.set 2 sp).set 8 env).set 9 KA.rootPageTable).set 18 Acquire.table
  let stack : Span := ⟨physical sp,104,fun _ => 0x69⟩
  let words := [(env,env+24),(env+8,env+32),(env+16,env+40),
    (env+24,n),(env+32,0x1a2345000),(env+40,0x80200000)]
  words.foldr (fun pair => Skip.withEntry (physical pair.1) pair.2) ⟨r,[stack]⟩

example : (do
    let (pc,t) ← Early.run entry (args 0) Capture.sites imageBank
    let (saved,_) ← access (physical (sp+48)) 8 none t.mem
    return (pc,saved)) = some ((rv_pc% KA.bootBorrow [109]),0) := by kernel_rfl

private def findRoot (i : PAddr) := do
  let (pc,s) ← Early.run entry (args 200) (Capture.sites ++ Setup.sites) imageBank
  Early.run pc (s.set 20 i) Index.sites imageBank

private def probe (i pte : PAddr) := do
  let (pc,t) ← findRoot i
  let u := Skip.withEntry 0x80201e00 pte t
  let (dest,v) ← Early.run pc u Lookup.sites imageBank
  return (dest,v.regs.get 26,v.regs.get 18,v.regs.get 24,v.regs.get 10)

example : probe 0 0 =
    some ((rv_pc% KA.bootBorrow [167]),0xffff800080201e00,0xffffe00002008000,0x1a2345000,0) :=
  by kernel_rfl

example : probe 17 0x123401 =
    some ((rv_pc% KA.bootBorrow [330]),0xffff800080201e00,0xffffe00002019000,0x1a2345000,0x123401) :=
  by kernel_rfl

-- A root word in the wrong slot cannot satisfy the load.
example : (do
    let (pc,t) ← findRoot 0
    Early.run pc (Skip.withEntry 0x80201e08 0 t) Lookup.sites imageBank) = none :=
  by kernel_rfl

end Tests.M0.BorrowCapture
