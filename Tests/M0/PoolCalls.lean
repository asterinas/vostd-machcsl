import M0.Runtime.Geometry.PoolCalls

/-! Run the same sequence at two different stack positions. Start with
one low page. The allocator uses it, fails a large request, succeeds in
the high pool and fails again. Test both the spill and the other slot. -/

namespace Tests.M0.PoolCalls
open MachCSL _root_.M0 M0.Runtime M0.Runtime.Allocation M0.Early M0.Regions.Normalize

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def cfg := { bootConfig with ram := ⟨0x80000000,0x100000000⟩, dtbReserve := 0x200000 }
private def start := Pools.Cursors.ofTails cfg 0xfffff000 0x100000000
private def sizes := [4096,2^32,4096,2^32]
private def addr : PAddr := KA.ostdInit + 0xf6

private def slot (a : PAddr) (n : Nat) (v : BitVec (8*n)) : Span := ⟨a,n,nthByte v⟩
private def memory : Memory :=
  [slot apFrame.slot 8 17,slot metaFrame.slot 8 29,
   slot Report.alloc 4 0,slot (Report.alloc + 8) 8 1,slot (Report.alloc + 0x10) 8 (table cfg),
   slot (Report.alloc + 0x18) 8 start.low.limit,slot (Report.alloc + 0x20) 8 start.high.tail,
   slot (Report.alloc + 0x28) 8 start.high.limit,slot bump 8 start.low.tail,
   slot (Report.alloc + 0x38) 8 start.high.tail]

private def pool : FreeRAM where
  free p := start.low.tail.toNat ≤ p ∧ p < start.high.limit.toNat
  allows a n := decide (start.low.tail.toNat ≤ a.toNat ∧ a.toNat + n ≤ start.high.limit.toNat)
  sound := by
    intro a n ok p lo hi
    obtain ⟨l,h⟩ := of_decide_eq_true ok
    exact ⟨Nat.le_trans l lo,Nat.lt_of_lt_of_le hi h⟩

private theorem valid : start.Valid pool cfg.ram := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    Or.inr ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
  · intro p lo hi
    exact ⟨lo,Nat.lt_of_lt_of_le hi (by decide)⟩
  intro p lo hi
  exact ⟨Nat.le_trans (by decide) lo,hi⟩

private def initial (f : CallFrame) : State :=
  ⟨(RegMap.set (fun _ => 0) 1 addr).set 2 f.sp,memory⟩

private theorem ready (f : CallFrame) (spill : Has memory f.slot 8) :
    Batch.Ready cfg (initial f) start f := by
  refine ⟨?_,rfl,by decide,rfl,rfl⟩
  change Fields cfg memory start.low.tail 0 start.high.tail f
  refine ⟨spill,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try decide +kernel
  change Whole Report.alloc 4 memory
  intro s mem
  simp only [memory,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem bounded : ∀ n ∈ sizes, Batch.Bounded n := by
  simp only [sizes,List.mem_cons,List.not_mem_nil,or_false]
  rintro n (rfl|rfl|rfl|rfl) <;> unfold Batch.Bounded Pools.Cursors.Pages <;> decide

example : (start.run sizes).1.map Pools.Cursors.Event.address =
    [some 0xfffff000,none,some 0x100000000,none] ∧
    (start.run sizes).2.low.tail = 0x100000000 ∧
    (start.run sizes).2.high.tail = 0x100001000 := by decide +kernel

example : Batch.Result cfg (initial apFrame) start sizes pool cfg.ram :=
  Batch.verify ⟨by decide,by decide⟩ sizes bounded valid (ready apFrame ⟨17,by decide +kernel⟩)

example : ∃ out k, Batch.Calls cfg (initial metaFrame) start (start.run sizes).1 out
      (start.run sizes).2 k metaFrame ∧
    Report.Word out.mem metaFrame.slot 8 addr ∧ Report.Word out.mem apFrame.slot 8 17 ∧
    out.regs.get 2 = metaFrame.sp := by
  have init := ready metaFrame ⟨29,by decide +kernel⟩
  obtain ⟨out,k,calls,final,_⟩ := (Batch.verify ⟨by decide,by decide⟩ sizes bounded valid init).returned
  exact ⟨out,k,calls,calls.spill init.fields (by intro no; contradiction),
    calls.preserve (by unfold Batch.Outside; decide +kernel) (by decide +kernel),final.stack⟩

end Tests.M0.PoolCalls
