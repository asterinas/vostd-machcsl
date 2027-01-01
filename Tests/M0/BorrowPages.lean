import M0.Runtime.Metadata.Borrow.Allocate.Proof
import M0.Runtime.Metadata.Borrow.Install.Link
import M0.Runtime.Metadata.Borrow.Follow.Spec
import M0.Runtime.Metadata.Borrow.Leaf.Spec

/-! Allocation, pointer installation, traversal and leaf writes use the
same test stack. Each case supplies its own register and memory contents. -/
namespace Tests.M0.BorrowPages
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata.Borrow
open Allocation (imageBank)

set_option maxRecDepth 65536
private def sp : PAddr := 0xffffffff80239000

/-! Replay the emitted allocator at its three call sites. Keep the
caller stack independent of the production boot and exercise both pools,
the exhausted branch, and a frame beyond the bootstrap direct map. -/
namespace AllocateCase
open M0.Runtime.Pools
open Report (alloc)
open Reserve (Level)
set_option maxHeartbeats 2600000

private def input (c : Cursors) (lock : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let reg := ((((r.set 2 sp).set 9 Setup.info).set 21 KA.allocator).set 23 Setup.direct).set 25 1
  let init := [(Reserve.tracking,0),(alloc,lock),(alloc+8,1),
    (alloc+24,c.low.limit),(alloc+40,c.high.limit),(alloc+48,c.low.tail),
    (alloc+56,c.high.tail),(physical (sp+96),4095)]
  init.foldr (fun w => Skip.withEntry w.1 w.2) ⟨reg,[]⟩

private def replay (l : Level) (c : Cursors) (lock : PAddr := 0) := do
  let (pc,s) ← Early.run (Reserve.request l) (input c lock) (Reserve.test l) imageBank
  guard (pc == Reserve.amoPC l)
  let (start,t) ← (Reserve.lock l).run s
  let (dest,u) ← Early.run start t (Reserve.check l ++ Allocate.sites l c) imageBank
  let (released,_) ← access alloc 4 none u.mem
  let (lo,_) ← access (alloc+48) 8 none u.mem
  let (hi,_) ← access (alloc+56) 8 none u.mem
  return ((dest,u.regs.get 1,u.regs.get 10),released,lo,hi)

private def low : Cursors := ⟨⟨0x80460000,0x80461000⟩,⟨0x100000000,0x100001000⟩⟩
private def high : Cursors := ⟨⟨0x80461000,0x80461000⟩,low.high⟩
private def empty : Cursors := ⟨high.low,⟨0x100001000,0x100001000⟩⟩

-- Exact fits are accepted. A full low pool falls through to the high one.
example (l : Level) : replay l low =
    some ((KA.memset,Commit.returnPC l,0xffff800080460000),0,0x80461000,0x100000000) :=
  by cases l <;> kernel_rfl

example (l : Level) : replay l high =
    some ((KA.memset,Commit.returnPC l,0xffff800100000000),0,0x80461000,0x100001000) :=
  by cases l <;> kernel_rfl

-- Failed requests release the lock without advancing either cursor.
example (l : Level) : replay l empty =
    some ((KA.unwrapFailed,(rv_pc% KA.bootBorrow [457]),Commit.location),0,0x80461000,0x100001000) :=
  by cases l <;> kernel_rfl

-- This entry rule does not model winning a contended lock.
example : replay .root low 1 = none := by kernel_rfl

-- The allocator can return an address for which the memset precondition
-- cannot be established. Stopping at the call keeps this case visible.
private def far : Cursors := ⟨high.low,⟨0x8000000000,0x8000001000⟩⟩

example : (replay .last far).map (fun result => (result.1.1,mapped result.1.2.2)) =
    some (KA.memset,false) := by kernel_rfl

end AllocateCase

/-! Replay the SH, pointer encoder and final SD at each inlined call.
The child can be above 4 GiB. A bad address must leave this path before
the SD, even if the destination entry itself is accessible. -/
namespace InstallCase
open Reserve (Level)
set_option maxHeartbeats 2600000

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

end InstallCase

/-! Run all three existing-pointer branches on a small table tree.
The final LBU observes the valid bit but leaves the full entry intact. -/
namespace FollowCase
set_option maxHeartbeats 1600000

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

end FollowCase

/-! Execute the leaf call from an independent stack, including the
physical SD, the two ISA policies, and both loop exits. -/
namespace LeafCase
set_option maxHeartbeats 4600000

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

end LeafCase

end Tests.M0.BorrowPages
