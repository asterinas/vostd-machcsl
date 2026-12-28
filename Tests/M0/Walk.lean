import M0.Runtime.Metadata.Borrow.Walk.Link
import M0.Runtime.Metadata.Borrow.Skip.Link
import M0.Runtime.Metadata.Borrow.Dive.Code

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
      some ((0xffffffff80256370,sp-96,2,0xffff801031245000,0xffff801031246000),
        some 0xabcdef02,some 123) := by kernel_rfl

example : (replay 72 2).map (fun (_,s) => s.regs.get 9) = some 1 := by kernel_rfl
example : (replay 72 1).isNone = true := by kernel_rfl
example : (replay 64 4).isNone = true := by kernel_rfl

-- Check the two exits deliberately excluded by Skip.consecutive.
-- A pointer recurses before the increment, even in the last slot.
private def last (pte : PAddr) (n : Nat) :=
  let a := 0xffff800080201ff8
  let r : RegMap := fun _ => 0
  let s : State := ⟨((r.set 19 a).set 20 (a+8)).set 21 1,[]⟩
  let word := Skip.withEntry 0x80201ff8 pte s
  (Early.run Walk.loadPC word (Skip.sites.take n) Allocation.imageBank).map
    fun (pc,t) => (pc,t.regs.get 19)

example : last (kPtr KA.l3PPN) 3 =
    some (0xffffffff8025637c,0xffff800080201ff8) := by kernel_rfl

example : last 0 5 = some (0xffffffff802563b6,0xffff800080202000) := by kernel_rfl

-- A non-root caller supplies its own child level and a page above 4 GiB.
-- The PTE carries a software flag outside the low nibble.
example : (do
    let (_,s) ← replay 72 3
    let a := s.regs.get 19
    let entry := Skip.withEntry 0x1031245000 (kPtr 0x2156789 ||| 0x200) s
    let (pc,t) ← Early.run Walk.loadPC entry (Skip.sites.take 3 ++ Dive.sites)
      ⟨0x1031245000,4096⟩
    return (pc,t.regs.get 1,t.regs.get 10,t.regs.get 11,t.regs.get 23,t.regs.get 19 == a)) =
      some (0xffffffff80256328,0xffffffff80256396,0x2156789000,2,0x80,true) := by kernel_rfl

end Tests.M0.Walk
