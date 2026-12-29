import M0.Runtime.FrameAllocator.Submit.Link
import M0.Runtime.FrameAllocator.Advance.Link
import M0.Runtime.FrameAllocator.ReturnAdd.Link
import M0.Runtime.Metadata.Borrow.Skip.Proof
import M0.Runtime.Kspace.Cache.Fields
import M0.Runtime.Kspace.Next.Spec

/-! Run the actual allocator takeover, table search and nested
interval subtraction. Validate the table publication and count
checks before the first record can be read. -/
namespace Tests.M0.FrameAllocator
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.FrameAllocator M0.Runtime.FrameAllocator.Iterator
open Allocation (imageBank)
open Report (alloc info)

set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

-- Move the vtable away from the start of rodata and give the receiver
-- a distinct value. Both dispatches must use the second word for lookup.
private def movedAllocator : Image :=
  let ref := KA.frameAllocatorRef
  let vt := if (physical ref).toNat < initRoPA.toNat + 64 then ref + 16 else ref - 56
  let words := 0x1234 + (vt.toNat <<< 64) +
    (Kspace.Next.allocator.toNat <<< (8 * (16 + 0x18))) + (Feed.exitPC.toNat <<< (8 * (16 + 0x28)))
  ⟨⟨64,[words]⟩,0,[⟨0,ref.toNat,(physical ref).toNat,16,16,4,8⟩,
    ⟨16,vt.toNat,(physical vt).toNat,48,48,4,8⟩]⟩

example : Feed.dataPtr movedAllocator = 0x1234 ∧
    Feed.ImageOK movedAllocator ∧ Kspace.Next.ImageOK movedAllocator := by
  refine ⟨by kernel_rfl,?_,?_⟩ <;>
    exact ⟨by kernel_rfl,by kernel_rfl,⟨by kernel_rfl,by kernel_rfl⟩,by kernel_rfl⟩

-- Changing the cache field offset is permitted, but a different base
-- register or a narrower load cannot certify a cache field.
open Kspace.Cache.Enter in
example :
    loadOffset 11 [⟨0,4,.load .ld 11 18 0x80⟩] = some 0x80 ∧
    loadOffset 11 [⟨0,4,.load .ld 11 17 0x80⟩] = none ∧
    loadOffset 11 [⟨0,4,.load .lw 11 18 0x80⟩] = none := by decide +kernel

private def state (once count tail tag : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let regs := ((r.set 2 KernelInit.linked.second).set 10 0x80600000).set 11 0x80900000
  let init := [(alloc,0x4040000000000000),(alloc+8,tag),(alloc+16,0x80400000),
    (alloc+32,0x100000000),(alloc+48,0x80903000),(alloc+56,tail),
    (info+0x3070,once),(info+0x3038,count),(info+0x48,1),
    (info+0x50,0x80000000),(info+0x58,0x200000),(info+0x60,8)]
  let s := init.foldr (fun (x : PAddr × PAddr) => Borrow.Skip.withEntry x.1 x.2) ⟨regs,[]⟩
  ⟨s.regs,⟨physical Take.stack,576,fun _ => 0⟩ :: s.mem⟩

private def beginWalk (s : State) := do
  let (pc,v) ← Early.run Take.entry s Take.prologue imageBank
  guard (pc == Take.lockPC)
  let (pc,w) ← Take.lock.run v
  Early.run pc w (Take.take ++ Start.sites) imageBank

private def initialRow (trim : List Site := []) :=
  FrameAllocator.Find.sites ++ FrameAllocator.Find.sites ++ Low.read ++ Low.later ++
    Low.active ++ trim ++ Low.save ++ initial ++ lowDone ++ readLow ++ chooseLoaded ++ highHead

private def deliver := FrameAllocator.Iterator.spill ++ pick ++ testEnd ++ readHigh ++ send ++ pad ++
  writeThird ++ stage ++ peek ++ readThird

private def replay (tail : PAddr) (middle : List Site) := do
  let (pc,s) ← beginWalk (state 2 2 tail 1)
  let (pc,t) ← Early.run pc s (initialRow [] ++ middle ++ deliver) imageBank
  let data ← [alloc,alloc+8].mapM fun a => Prod.fst <$> access a 8 none t.mem
  return (pc,t.regs.get 11,t.regs.get 16,t.regs.get 25,data)

private def expected :=
  some (Feed.Log.entry,0x80000000#64,0x80200000#64,Mark.cursor 2,[0x4040000000000000#64,0])

example : replay 0x100001000 (highAfter ++ active) = expected := by kernel_rfl
example : replay 0 (highBefore ++ highEmpty ++ inactive) = expected := by kernel_rfl

example : beginWalk (state 2 2 0 0) = none := by kernel_rfl
example : beginWalk (state 1 2 0 1) = none := by kernel_rfl
example : beginWalk (state 2 513 0 1) = none := by kernel_rfl

example : (do
    let (pc,s) ← beginWalk (state 2 0 0 1)
    Prod.fst <$> Early.run pc s Find.check imageBank) = some Find.stop := by kernel_rfl

/- The callback has already saved and restored the iterator flags
and registers. Resume through an exhausted row, then through a row
whose upper remainder must produce a second call. -/
private def reenter (wide : Bool) (suffixSites : List Site) := do
  let s := state 2 2 0x100001000 1
  let m := if wide then Allocation.put (info+0x58) 8 0x1000000 s.mem else s.mem
  let (pc,t) ← beginWalk ⟨s.regs,m⟩
  let trim := if wide then Low.trim else []
  let setup := initialRow trim ++ highAfter ++ active ++ deliver
  let (pc,u) ← Early.run pc t setup imageBank
  guard (pc == Feed.Log.entry)
  let caller := State.mk ((u.regs.set 1 0).set 15 0)
    (Allocation.put (physical (Take.stack+8)) 8 (u.regs.get 15) u.mem)
  let route := Resume.reset ++ fetch ++ peek ++ readThird ++ exhausted ++ pick ++
    testEnd ++ readHigh ++ again ++ lowDone ++ readLow ++ suffixSites
  Early.run Feed.returnPC caller route imageBank

example : (do
    let (pc,u) ← reenter false (lowAgain ++ Start.resume ++ FrameAllocator.Find.check ++ Return.sites)
    return (pc,u.regs.get 2,u.regs.get 8,u.regs.get 9)) =
    some (Take.returnPC,KernelInit.linked.second,0x80600000,0x80900000) := by kernel_rfl

example : (do
    let (pc,u) ← reenter true (chooseLoaded ++ highHead ++ highAfter ++ active ++ deliver)
    return (pc,u.regs.get 11,u.regs.get 16)) =
    some (Feed.Log.entry,0x80903000,0x81000000) := by kernel_rfl

private def unlock (callback caller : PAddr) := do
  let r : RegMap := fun _ => 0
  let regs := ((r.set 2 Add.sp).set 3 KA.cpuLocal).set 19 callback
  let init : List (PAddr × PAddr) := [(Borrow.buddySizePA,0),(Borrow.buddyLockPA,1),(ReturnAdd.totalPA,0x208000)]
  let s := init.foldr (fun (x : PAddr × PAddr) => Borrow.Skip.withEntry x.1 x.2) ⟨regs,[]⟩
  let stack := (⟨physical Add.sp,128,fun _ => 0⟩ : Span)
  let saved : List (PAddr × PAddr) := [(8,Buddy.base),(16,caller),(112,0xabc),(120,Feed.returnPC)]
  let mem := saved.foldl (fun m (x : PAddr × PAddr) =>
    Allocation.put (physical (Add.sp+x.1)) 8 x.2 m) (stack::s.mem)
  let (pc,t) ← Early.run ReturnAdd.entry ⟨s.regs,mem⟩ ReturnAdd.sites imageBank
  let data ← [Borrow.buddySizePA,Borrow.buddyLockPA,ReturnAdd.totalPA].mapM
    fun p => Prod.fst <$> access p 8 none t.mem
  return (pc,t.regs.get 2,t.regs.get 8,data)

example : unlock 0 0 =
    some (Feed.returnPC,Take.stack,0xabc,[0x208000,0,0x208000]) := by kernel_rfl

example : unlock 1 0 = none := by kernel_rfl
example : unlock 0 1 = none := by kernel_rfl

end Tests.M0.FrameAllocator


