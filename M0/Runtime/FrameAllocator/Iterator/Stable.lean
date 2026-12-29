import M0.Runtime.FrameAllocator.Iterator.Spec

/-! The cursor, bounds and low right piece are live across both
selectors. The register checks below also protect gp. -/
namespace M0.Runtime.FrameAllocator

open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Scan (Side Interval)
open Take (stack)
open PadIntegral (Read)

theorem Buffered.keep {m t : Memory} {base x : PAddr} {p : Pair} {n : Nat}
    (old : Buffered m base p) (w : Writes m t x n)
    (a : apart x n (physical base) 8 := by decide +kernel)
    (b : apart x n (physical (base+8)) 8 := by decide +kernel)
    (c : apart x n (physical (base+16)) 8 := by decide +kernel)
    (d : apart x n (physical (base+24)) 8 := by decide +kernel) : Buffered t base p :=
  ⟨⟨old.start.1,w.keep old.start.2 a⟩,⟨old.stop.1,w.keep old.stop.2 b⟩,
   ⟨old.third.1,w.keep old.third.2 c⟩,⟨old.last.1,w.keep old.last.2 d⟩⟩

namespace Iterator

def Keeps (s t : RegMap) : Prop :=
  ∀ k ∈ ([1,2,3,5,6,7,9,10,12,13,14,18,24,25,28,29,30,31] : List (BitVec 5)),
    t.get k = s.get k

variable {n j : Nat} {s t : State} {p : Pair} {d : Interval}

theorem Stable.replace (h : Stable n j p d s) (t : State)
    (saved : Buffered t.mem (stack+328) p)
    (same : Keeps s.regs t.regs := by
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) :
    Stable n j p d t := by
  have copy (k : BitVec 5) (ok : k ∈ [1,2,3,5,6,7,9,10,12,13,14,18,24,25,28,29,30,31] :=
      by decide) : t.regs.get k = s.regs.get k := same k ok
  obtain ⟨⟨⟨sp,limit,high,third,second,first,usable,two,empty,trace⟩,ptr⟩,_,lo,hi,base,tail,x,y⟩ := h
  exact ⟨⟨⟨(copy 2).trans sp,(copy 9).trans limit,(copy 5).trans high,(copy 6).trans third,
    (copy 7).trans second,(copy 28).trans first,(copy 29).trans usable,(copy 30).trans two,
    (copy 31).trans empty,(copy 1).trans trace⟩,(copy 25).trans ptr⟩,saved,(copy 18).trans lo,
    (copy 24).trans hi,(copy 10).trans base,(copy 12).trans tail,(copy 13).trans x,(copy 14).trans y⟩

def prev : Side → Option Side
  | .left => none
  | .right => some .left

def addr (base : PAddr) (k : Side) := base + (position (prev k) <<< 4)

theorem reads {m : Memory} (base : PAddr) (h : Buffered m base p) (k : Side) :
    Read imageBank m (addr base k) 8 (p.get k).lo ∧
    Read imageBank m (addr base k+8) 8 (p.get k).hi := by
  cases k
  · have loc : addr base .left = base := BitVec.add_zero _
    rw [loc]
    exact ⟨h.start,h.stop⟩
  change Read imageBank m (base+16) 8 p.right.lo ∧ Read imageBank m (base+16+8) 8 p.right.hi
  rw [BitVec.add_assoc]
  exact ⟨h.third,h.last⟩

theorem bump (k : Side) : position (prev k) + 1 = k.index := by cases k <;> rfl

theorem selected (k : Side) (ok : (p.get k).nonempty = true) :
    p.poll (prev k) = some k := by
  cases k <;> simp only [Pair.get] at ok <;> simp only [Pair.poll,prev,Pair.select,ite_eq_left ok]

theorem skipped (k : Side) (empty : ¬ (p.get k).nonempty = true) :
    p.poll (prev k) = p.poll (some k) := by
  cases k <;> simp only [Pair.get] at empty <;> simp only [Pair.poll,prev,Pair.select,ite_eq_right empty]

end Iterator
end M0.Runtime.FrameAllocator
