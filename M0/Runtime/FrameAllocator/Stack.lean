import M0.Runtime.Allocation.Frame
import M0.DeviceTree.Node.Split

/-! Reuse a stack-based contract after the descriptor allocation has
added a span in front of the kernel stack. Its address is disjoint from
the stack, so exchanging the two spans preserves reads and ownership. -/
namespace M0.Runtime.FrameAllocator
open MachCSL LeanRV64D M0.Early Allocation Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

def stackArea (xs : Bytes) : Span := ⟨initStackPA,initStackSize,xs⟩

def Framed (m : Memory) : Prop :=
  ∃ (head : Span) (xs : Bytes) (tail : Memory), m = head :: stackArea xs :: tail ∧
    initStackPA.toNat + initStackSize < head.base.toNat

variable {m t : Memory} {head : Span} {xs ys : Bytes}

theorem Framed.keep (h : Framed m) (s : Shape m t) : Framed t := by
  obtain ⟨⟨a,n,data⟩,stack,rest,rfl,hi⟩ := h
  have eq := s.spans
  match t with
  | [] => contradiction
  | [_] => cases eq
  | ⟨b,k,x⟩ :: ⟨c,l,y⟩ :: tail =>
    simp only [spanLayout,stackArea,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩ := eq
    exact ⟨_,y,tail,rfl,hi⟩

theorem stackWord {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (hi : initStackPA.toNat + initStackSize < head.base.toNat) :
    Report.Word (head :: stackArea xs :: m) a n x ↔
      Report.Word (stackArea xs :: head :: m) a n x := by
  by_cases hit : (stackArea xs).covers a n = true
  · have outside : head.covers a n ≠ true := by
      intro miss
      rw [Span.covers,Bool.and_eq_true] at hit miss
      have upper : a.toNat+n ≤ initStackPA.toNat + initStackSize :=
        of_decide_eq_true hit.2
      have low : head.base.toNat ≤ a.toNat := of_decide_eq_true miss.1
      omega
    rw [cons_word outside, head_word hit, head_word hit]
  rw [cons_word hit]
  by_cases first : head.covers a n = true
  · rw [head_word first,head_word first]
  rw [cons_word first,cons_word hit,cons_word first]

/-- Replace just the part of the stack below the caller's stack pointer. -/
theorem stackWrites {n : Nat} (limit : n ≤ initStackSize)
    (hi : initStackPA.toNat + initStackSize < head.base.toNat)
    (keep : ∀ i, n ≤ i → ys i = xs i) :
    Writes (head :: stackArea xs :: m) (head :: stackArea ys :: m) initStackPA n := by
  have outside : head.covers initStackPA n ≠ true := by
    intro miss
    simp [Span.covers] at miss
    omega
  have hit : (stackArea xs).covers initStackPA n = true := by
    simpa [stackArea,Span.covers] using limit
  have edit : write xs 0 n (read ys 0 n) = ys := by
    funext i
    rw [write]
    split
    · rw [nth_read _ _ _ _ (by omega),Nat.add_sub_of_le (by omega)]
    exact (keep i (by omega)).symm
  have w := Writes.store (head :: stackArea xs :: m) initStackPA n (read ys 0 n)
  rw [put,ite_eq_right outside,put,ite_eq_left hit] at w
  have eq : (stackArea xs).set initStackPA n (some (read ys 0 n)) = stackArea ys := by
    simp only [stackArea,Span.set,Span.offset,Nat.sub_self,edit]
  rw [eq] at w
  exact w

theorem exchange [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (d e : Span) (m : Memory) :
    (State.mk r (d :: e :: m)).own (GF := GF) cpu ⊢ (State.mk r (e :: d :: m)).own cpu := by
  simp only [State.own,owns]
  iintro ⟨Hr,Hd,He,Hm⟩
  iframe Hr He Hd Hm

end M0.Runtime.FrameAllocator
