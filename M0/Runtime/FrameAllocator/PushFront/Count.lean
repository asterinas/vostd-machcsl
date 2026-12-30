import M0.Runtime.FrameAllocator.Insertion.Count
import M0.Runtime.FrameAllocator.PushFront.Links

/-! Increment the list length and the byte total after installing
the new head. The machine adds the inserted size modulo 2^64. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

def incLength (k : Nat) (m : Memory) (len : PAddr := 0) :=
  Insertion.Count.incLength Buddy.set k m len
def incTotal (k : Nat) (total : PAddr) (m : Memory) (len : PAddr := 0) :=
  Insertion.Count.incTotal Buddy.set 32 k total m len

def countedAt := Insertion.Count.counted Buddy.set 32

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
    (readTotal : Read imageBank t.mem Buddy.totalVA 8 total) :
    Early.run countPC t count imageBank = some (popPC,countedAt k len total t) := by
  exact Insertion.Count.run (t := t) (k := k) (p := countPC) (capacity := 32)
    (xs := count) (by kernel_rfl) (by decide) atList atSet atSize readLen readTotal

theorem countRun (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Early.run countPC (linked b lo k id t) count imageBank =
      some (popPC,counted b lo k id total t) := by
  have atLength : (field k 16).toNat = (slot k).toNat + 16 := l.location 16
  have before := l.beforeTotal 16
  have below := l.below
  have readLen : Read imageBank (linked b lo k id t).mem (Buddy.buddyVA k+16) 8 0 :=
    ⟨Buddy.legalVA h.ready.small 16,linkedKeep l (p := field k 16) h.ready.vacant.length
      (.inl (by omega)) (by omega)⟩
  have readTotal : Read imageBank (linked b lo k id t).mem Buddy.totalVA 8 total :=
    ⟨by decide +kernel,linkedKeep l (p := totalPA) h.ready.vacant.total
      (.inl (by omega)) (Nat.le_refl _)⟩
  exact countAt (t := linked b lo k id t) h.list h.ready.set h.ready.size readLen readTotal

end M0.Runtime.FrameAllocator.PushFront
