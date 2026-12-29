import M0.Runtime.Metadata.Borrow.Walk.Link
import M0.Runtime.Metadata.Borrow.Skip.Link
import M0.Runtime.Metadata.Borrow.Finish.Link
import M0.Runtime.Metadata.Borrow.Update.Link
import M0.Runtime.Metadata.Borrow.Writeback.Code
import M0.Runtime.Metadata.Borrow.Publish.Code

/-! A relocated stack and a page above 4 GiB. Check the two page ends,
the recursive level, and both extremal save slots without supplying any
page table bytes before the first load. -/
namespace Tests.M0.Walk
open MachCSL _root_.M0 M0.Early M0.Runtime
open M0.Runtime.Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

private def sp : PAddr := 0xffffffff80239000

private def replay (below : Nat) (level : PAddr) :=
  let r : RegMap := fun k => BitVec.ofNat 64 (k.toNat + 100)
  let r := (((r.set 2 sp).set 1 0xabcdef02).set 10 0x1031245000).set 11 level
  let m := [Span.mk (physical sp - BitVec.ofNat 64 below) below (fun _ => 0x77)]
  Early.run Root.dfsPC ⟨r,m⟩ Walk.sites Allocation.imageBank

private def spill (s : State) (i : PAddr) :=
  (access (physical (sp - i)) 8 none s.mem).map Prod.fst

example :
    (replay 72 3).map (fun (pc,s) =>
      ((pc,s.regs.get 2,s.regs.get 9,s.regs.get 19,s.regs.get 20),
        spill s 8,spill s 72)) =
      some (((rv_pc% KA.bootDfs [27]),sp-96,2,0xffff801031245000,0xffff801031246000),
        some 0xabcdef02,some 123) := by kernel_rfl

example : (replay 72 2).map (fun (_,s) => s.regs.get 9) = some 1 := by kernel_rfl
example : (replay 72 1).isNone = true := by kernel_rfl
example : (replay 64 4).isNone = true := by kernel_rfl

-- Check the two exits deliberately excluded by Skip.consecutive.
-- A pointer recurses before the increment, even in the last slot.
private def last (pte : PAddr) (n : Nat) :=
  let a := Walk.cursorAt KA.rootPageTable 511
  let r : RegMap := fun _ => 0
  let s : State := ⟨((r.set 19 a).set 20 (a+8)).set 21 1,[]⟩
  let word := Skip.withEntry (pteAddr KA.rootPPN 511) pte s
  (Early.run Walk.loadPC word (Skip.sites.take n) Allocation.imageBank).map
    fun (pc,t) => (pc,t.regs.get 19)

example : last (kPtr KA.l3PPN) 3 =
    some ((rv_pc% KA.bootDfs [30]),Walk.cursorAt KA.rootPageTable 511) := by kernel_rfl

example : last 0 5 = some ((rv_pc% KA.bootDfs [48]),Walk.cursorAt KA.rootPageTable 512) := by kernel_rfl

-- A non-root caller supplies its own child level and a page above 4 GiB.
-- The PTE carries a software flag outside the low nibble.
example : (do
    let (_,s) ← replay 72 3
    let a := s.regs.get 19
    let entry := Skip.withEntry 0x1031245000 (kPtr 0x2156789 ||| 0x200) s
    let (pc,t) ← Early.run Walk.loadPC entry (Skip.sites.take 3 ++ Dive.sites)
      ⟨0x1031245000,4096⟩
    return (pc,t.regs.get 1,t.regs.get 10,t.regs.get 11,t.regs.get 23,t.regs.get 19 == a)) =
      some (KA.bootDfs,(rv_pc% KA.bootDfs [38]),0x2156789000,2,0x80,true) := by kernel_rfl

-- The epilogue must reload the saved return address and the parent's
-- cursor, even when both live registers were clobbered in the callee.
example : (do
    let (_,s) ← replay 72 2
    let dirty := (s.set 1 0xdead).set 19 0xfeed
    let (pc,t) ← Early.run Skip.exitPC dirty Finish.sites Allocation.imageBank
    return (pc,t.regs.get 2,t.regs.get 8,t.regs.get 19,t.regs.get 23)) =
      some (0xabcdef02,sp,108,119,123) := by kernel_rfl

-- A set software flag and a physical address above 4 GiB. Check
-- both owned fields and the byte gap up to the first saved register.
private def base : PAddr := 0xffffffff80236040
private def call (pa : PAddr) (tag : PAddr := 1) (depth : Nat := 16) : Option (PAddr × State) :=
  let r : RegMap := fun i => BitVec.ofNat 64 i.toNat
  let r := ((((r.set 8 3).set 2 base).set 18 pa).set 21 tag).set 23 0x80
  let s := State.mk r [Span.mk (physical base - BitVec.ofNat 64 depth) (96+depth) (fun _ => 0xfc)]
  Early.run Dive.returnPC s Update.sites Allocation.imageBank

private def packed := do
  let (pc,t) ← call 0x1234567000
  let (kind,_) ← access (physical base + 8) 8 none t.mem
  let (pa,_) ← access (physical base + 16) 8 none t.mem
  let (saved,_) ← access (physical base + 24) 8 none t.mem
  return (pc,t.regs.get 1,t.regs.get 10,t.regs.get 11,kind,pa,saved)

example : packed = some (KA.pteFromRepr,(rv_pc% KA.bootDfs [46]),base+8,3,
    0xfcfcfcfcfcfcc001,0x1234567000,0xfcfcfcfcfcfcfcfc) := by kernel_rfl

private def convert (pa : PAddr) (tag : PAddr := 1) (depth : Nat := 16) := do
  let (pc,s) ← call pa tag depth
  let (ret,t) ← Early.run pc s Encode.sites Allocation.imageBank
  return (ret,t.regs.get 10,t.regs.get 2,t.regs.get 19)

example : convert 0x1234567000 =
    some ((rv_pc% KA.bootDfs [46]),0x48d159f01,base,19) := by kernel_rfl

-- A misaligned child, an address outside the mask and a different
-- tag all leave this path. The callee also needs a full 16-byte frame.
example : convert 0x1234567008 = none := by kernel_rfl

example : convert 0x40000000000000 = none := by kernel_rfl
example : convert KA.bootL2 2 = none := by kernel_rfl
example : convert KA.bootL2 1 8 = none := by kernel_rfl

-- Execute the actual SD with a separate copy of the selected PTE. The
-- two returns have distinct child pages and take opposite BEQ branches.
private def sd : List Site :=
  rv_sites% KA.metadataSnapshot [Update.returnPC,Unwind.jumpPC]

example : Early.code sd = Writeback.storeCode := by kernel_rfl

private def writeback (level addr limit : PAddr) (ppn : BitVec 44) := do
  let r : RegMap := fun i => BitVec.ofNat 64 i.toNat
  let r := (((r.set 2 base).set 8 level).set 18 (ppn.zeroExtend 64 <<< 12)).set 21 1
  let r := ((r.set 19 (addr + 0xffff800000000000)).set 20 limit).set 23 0
  let stack := Span.mk (physical base - 16) 112 (fun _ => 0xfc)
  let s := Skip.withEntry addr (kPtr ppn) ⟨r,[stack]⟩
  let (pc,t) ← Early.run Dive.returnPC s (Update.sites ++ Encode.sites) Allocation.imageBank
  let (dest,u) ← Early.run pc t (sd ++ Unwind.edgeSites) Allocation.imageBank
  let (word,_) ← access addr 8 none u.mem
  return (t.regs.get 19,t.regs.get 10,word,dest,u.regs.get 19)

example : writeback 3 (pteAddr KA.l3PPN 510) (Walk.cursorAt KA.bootL3 512) KA.l2PPN =
    some (Walk.cursorAt KA.bootL3 510,kPtr KA.l2PPN ||| 0x100,ptrWithRSW KA.l2PPN 1,
      Walk.loadPC,Walk.cursorAt KA.bootL3 511) := by kernel_rfl

example : writeback 4 (pteAddr KA.rootPPN 511) (Walk.cursorAt KA.rootPageTable 512) KA.l3PPN =
    some (Walk.cursorAt KA.rootPageTable 511,kPtr KA.l3PPN ||| 0x100,ptrWithRSW KA.l3PPN 1,
      Skip.exitPC,Walk.cursorAt KA.rootPageTable 512) := by kernel_rfl

-- Relocate the table, poison the old payload and the four bytes between
-- the lock and the tag. A truncated payload must fail on the second SD.
private def publish (bytes : Nat) :=
  let r : RegMap := fun _ => 0
  let a := physical (sp+8)
  let span := Span.mk a bytes (fun i =>
    if i = 0 then 1 else if 4 ≤ i ∧ i < 8 then 0xa5 else if 16 ≤ i then 0xcc else 0)
  let s : State := ⟨(r.set 18 sp).set 9 0x1234567000,[span]⟩
  Early.run Root.returnPC s Metadata.Borrow.Publish.sites Allocation.imageBank

example : (do
    let (pc,t) ← publish 24
    let a := physical (sp+8)
    let (lock,_) ← access a 8 none t.mem
    let (tag,_) ← access (a+8) 8 none t.mem
    let (root,_) ← access (a+16) 8 none t.mem
    return (pc,lock,tag,root)) =
    some ((rv_pc% KA.bootBorrow [105]),0xa5a5a5a500000001,1,0x1234567000) := by kernel_rfl

example : publish 23 = none := by kernel_rfl

end Tests.M0.Walk
