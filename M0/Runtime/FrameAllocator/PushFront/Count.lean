import M0.Runtime.FrameAllocator.PushFront.Links

/-! Increment the list length and the byte total after installing
the new head. The machine adds the inserted size modulo 2^64. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read load)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

def incLength (k : Nat) (m : Memory) (len : PAddr := 0) := put (field k 16) 8 (len+1) m
def incTotal (k : Nat) (total : PAddr) (m : Memory) (len : PAddr := 0) :=
  put totalPA 8 (total+Buddy.size k) (incLength k m len)

def countedAt (k : Nat) (len total : PAddr) (u : State) : State :=
  ⟨(((u.regs.set 11 len).set 12 total).set 11 (len+1)).set 12 (total+Buddy.size k),
    incTotal k total u.mem len⟩

def counted (b : BootConfig) (lo : PAddr) (k : Nat) (id total : PAddr) (t : State) : State :=
  countedAt k 0 total (linked b lo k id t)

theorem linkedKeep {p : PAddr} {n : Nat} {v : BitVec (8*n)} (l : Layout b lo k)
    (old : Word t.mem p n v) (away : apart (slot k) 16 p n)
    (early : p.toNat+n ≤ totalPA.toNat+8) :
    Word (linked b lo k id t).mem p n v :=
  (linksEdit l _).keep ((publishEdit l _ id).keep
    (other old (.inr (Nat.le_trans early (l.upperAt 7))) _) away)
    (.inr (Nat.le_trans early l.upper))

theorem countAt {len : PAddr}
    (atList : t.regs.get 10 = Buddy.buddyVA k)
    (atSet : t.regs.get 27 = Buddy.set) (atSize : t.regs.get 19 = Buddy.size k)
    (readLen : Read imageBank t.mem (Buddy.buddyVA k+16) 8 len)
    (readTotal : Read imageBank t.mem (Buddy.set+0x400) 8 total) :
    Early.run countPC t count imageBank = some (popPC,countedAt k len total t) := by
  have list := congrArg (· + 16) atList
  have set := congrArg (· + 0x400) atSet
  have totalSlot : Has (incLength k t.mem len) totalPA 8 :=
    (show Has t.mem totalPA 8 from ⟨_,readTotal.2⟩).put _ _ _
  have add : total + t.regs.get 19 = total + Buddy.size k := by rw [atSize]
  apply Instruction.link (ops :=
    [⟨countPC,countPC+2,.load .ld 11 10 16⟩,
     ⟨countPC+2,countPC+6,.load .ld 12 27 0x400⟩,
     ⟨countPC+6,countPC+8,.core (.simple (.addi 11 11 1))⟩,
     ⟨countPC+8,countPC+10,.core (.simple (.add 12 12 19))⟩,
     ⟨countPC+10,countPC+12,.store .sd 10 11 16⟩,
     ⟨countPC+12,popPC,.store .sd 27 12 0x400⟩]) (by kernel_rfl)
  erw [load (op := .ld) readLen (by exact list),load (op := .ld) readTotal (by exact set),
    Steps.addi (len+1),Segment.add (total + Buddy.size k) (by exact add),
    Segment.store (op := .sd) readLen.1 ⟨_,readLen.2⟩ (len+1) (by exact list),
    Segment.store (op := .sd) readTotal.1 totalSlot (total+Buddy.size k) (by exact set)]
  rfl

theorem countRun (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Early.run countPC (linked b lo k id t) count imageBank =
      some (popPC,counted b lo k id total t) := by
  have atLength : (field k 16).toNat = (slot k).toNat + 16 := l.location 16
  have before := l.beforeTotal 16
  have below := l.below
  have readLen : Read imageBank (linked b lo k id t).mem (Buddy.buddyVA k+16) 8 0 :=
    ⟨Buddy.legalVA h.ready.small 16,linkedKeep l (p := field k 16) h.ready.vacant.length
      (.inl (by omega)) (by omega)⟩
  have readTotal : Read imageBank (linked b lo k id t).mem (Buddy.set+0x400) 8 total :=
    ⟨by decide +kernel,linkedKeep l (p := totalPA) h.ready.vacant.total
      (.inl (by omega)) (Nat.le_refl _)⟩
  exact countAt (t := linked b lo k id t) h.list h.ready.set h.ready.size readLen readTotal

end M0.Runtime.FrameAllocator.PushFront
