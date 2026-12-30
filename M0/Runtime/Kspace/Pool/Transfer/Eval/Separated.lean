import M0.Runtime.Kspace.Pool.Transfer.Eval.Portion

/-! Exact preservation of the buddy exclusion used by the low-order
local inserts. Popping a head preserves the property. A split places
each returned half in a previously empty order. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

namespace Separated

theorem peer (a : PAddr) (k : Nat) :
    Buddy.buddyAddr (Buddy.buddyAddr a k) k = a := by
  rw [Buddy.buddyAddr,Buddy.buddyAddr,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem different (a : PAddr) (small : k < 32) : Buddy.buddyAddr a k ≠ a := by
  intro same
  have eq := congrArg (fun v => a ^^^ v) same
  simp only [Buddy.buddyAddr,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at eq
  have size := Buddy.size_nat small
  rw [eq] at size
  exact Nat.ne_of_gt (Split.pos k) size.symm

theorem add (prior : Separated g) (away : Buddy.buddyAddr a k ∉ g.heads k) :
    Separated (g.add a k) := by
  intro j b small mem other
  by_cases same : k = j
  · subst j
    simp only [Model.add,ite_true,List.mem_cons] at mem other
    rcases mem with rfl | old
    · exact away (other.resolve_left (different _ (by omega)))
    rcases other with eq | old'
    · rw [← eq,peer] at away
      exact away old
    exact prior small old old'
  simp only [Model.add,same,ite_false] at mem other
  exact prior small mem other

theorem pop (prior : Separated g) (k : Nat) : Separated (Stock.pop g k) := by
  intro i b small mem other
  by_cases same : k = i
  · subst i
    simp only [Stock.pop,ite_true] at mem other
    exact prior small (List.mem_of_mem_tail mem) (List.mem_of_mem_tail other)
  simp only [Stock.pop,same,ite_false] at mem other
  exact prior small mem other

theorem distribute (prior : Separated g) (a : PAddr)
    (skip : ∀ i, k ≤ i → i < j → g.heads i = []) :
    Separated (Split.distribute a k j g) := by
  induction j generalizing g with
  | zero => exact prior
  | succ i ih =>
    rw [Split.distribute]
    split
    · rename_i lo
      apply ih
      · exact prior.add (k := i) (a := Split.right a i) (by rw [skip i lo (by omega)]; simp)
      intro r le lt
      simp only [Stock.insert,show i ≠ r by omega,ite_false,skip r le (by omega)]
    exact prior

theorem current {b : BootConfig} {mem : Memory} (prior : Separated g)
    (stored : Lists.Stored b mem g) (small : k < 32) : Separated (Serve.current g k) := by
  rw [Serve.current]
  split
  · rw [Success.result]
    change Separated (Split.distribute _ _ _ (Stock.pop g _))
    apply (prior.pop _).distribute
    intro i lo hi
    simp only [Stock.pop,show selected g k ≠ i by omega,ite_false]
    exact GlobalSearch.selected_skipped stored small lo hi
  exact prior

end Separated

end M0.Runtime.Kspace.Pool.Transfer.Pools
