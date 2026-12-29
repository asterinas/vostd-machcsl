import M0.Runtime.Metadata.Borrow.Allocate.Proof

/-! Replay the emitted allocator at its three call sites. Keep the
caller stack independent of the production boot and exercise both pools,
the exhausted branch, and a frame beyond the bootstrap direct map. -/
namespace Tests.M0.BorrowAllocate
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Pools
open M0.Runtime.Metadata.Borrow
open Allocation (imageBank)
open Report (alloc)
open Reserve (Level)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

private def sp : PAddr := 0xffffffff80239000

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
    some ((0xffffffff802784ce,Commit.returnPC l,0xffff800080460000),0,0x80461000,0x100000000) :=
  by cases l <;> kernel_rfl

example (l : Level) : replay l high =
    some ((0xffffffff802784ce,Commit.returnPC l,0xffff800100000000),0,0x80461000,0x100001000) :=
  by cases l <;> kernel_rfl

-- Failed requests release the lock without advancing either cursor.
example (l : Level) : replay l empty =
    some ((0xffffffff802779b4,0xffffffff80255fe4,Commit.location),0,0x80461000,0x100001000) :=
  by cases l <;> kernel_rfl

-- This entry rule does not model winning a contended lock.
example : replay .root low 1 = none := by kernel_rfl

-- The allocator can return an address for which the memset precondition
-- cannot be established. Stopping at the call keeps this case visible.
private def far : Cursors := ⟨high.low,⟨0x8000000000,0x8000001000⟩⟩

example : (replay .last far).map (fun result => (result.1.1,mapped result.1.2.2)) =
    some (0xffffffff802784ce,false) := by kernel_rfl

end Tests.M0.BorrowAllocate
