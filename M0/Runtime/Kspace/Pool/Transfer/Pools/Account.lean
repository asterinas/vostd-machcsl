import M0.Runtime.Kspace.Pool.Transfer.Pools.Volume
import M0.Runtime.Kspace.Pool.Transfer.Pools.Partition

/-! A conserved natural number counts both pools and any bytes held
between a global allocation and its last local insertion. This proves
that the two machine counters never wrap, including during recursion. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Buddy (chunkBytes)
open Serve (granted consumed)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def outstanding : Option Pending → Nat
  | none => 0
  | some p => p.count * chunkBytes p.order

structure Account (budget : Nat) (x : View) : Prop where
  source : Exact x.g 32
  target : Exact x.l 18
  total : x.g.amount.toNat + x.l.amount.toNat + outstanding x.pending = budget
  long : ∀ {p}, x.pending = some p → 1 < p.count → p.order = 17
  fits : budget < 2^64

variable {g : Model} {h : Heap} {x y : View} {budget k n : Nat} {a : PAddr}

theorem Exact.move {m n : Model} {cap : Nat} (ok : Exact m cap)
    (heads : n.heads = m.heads) (amount : n.amount = m.amount) : Exact n cap := by
  unfold Exact
  rw [amount,volume_same heads,ok]

theorem Account.start (ok : Exact g 32) : Account g.amount.toNat (initial g) := by
  refine ⟨ok,?_,rfl,?_,g.amount.isLt⟩
  · unfold Exact
    rw [volume_empty (m := (initial g).l) (fun _ => rfl)]; rfl
  intro p pending
  cases pending

theorem Account.allocate {out : Option PAddr} (ok : Account budget x)
    (small : k < 32) (step : alloc x k out y) :
    Account budget y ∧ y.g.amount.toNat + consumed x.g k = x.g.amount.toNat := by
  obtain ⟨clear,_,_,rfl⟩ := step
  obtain ⟨source,change⟩ := ok.source.debit small
  refine ⟨⟨source,ok.target.move rfl rfl,?_,?_,ok.fits⟩,change⟩
  · have eq : outstanding (after x k).pending = consumed x.g k := by
      by_cases hit : granted x.g k <;> simp only [after,consumed,hit,ite_true,ite_false,
        outstanding,pieces]
    have total := ok.total
    rw [clear,outstanding,Nat.add_zero] at total
    rw [eq,Nat.add_right_comm]
    exact (congrArg (· + x.l.amount.toNat) change).trans total
  intro p pending many
  by_cases hit : granted x.g k
  · rw [after,ite_eq_left hit] at pending
    obtain rfl := Option.some.inj pending.symm
    change 1 < 2^(k-17) at many
    apply Nat.min_eq_right
    by_cases enough : 17 ≤ k
    · exact enough
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.pow_zero] at many
    omega
  rw [after,ite_eq_right hit] at pending
  cases pending

theorem Account.advance (ok : Account budget x) (pending : x.pending = some ⟨a,k,n+1⟩) :
    outstanding x.pending = outstanding (credit x a k).pending + chunkBytes k := by
  cases n with
  | zero => simp [pending,credit,outstanding]
  | succ j =>
    have eq : k = 17 := ok.long pending (by change 1 < j.succ+1; omega)
    subst k
    simp only [credit,pending,outstanding,Nat.succ_mul]

theorem Account.inserted (ok : Account budget x)
    (small : k < 18) (step : insert x a k y) :
    Account budget y ∧ y.g.amount = x.g.amount := by
  obtain ⟨⟨n,pending⟩,_,_,rfl⟩ := step
  have delta := ok.advance pending
  have total := ok.total
  have fits := ok.fits
  have noWrap : x.l.amount.toNat + chunkBytes k < 2^64 := by omega
  have amount : (credit x a k).l.amount.toNat = x.l.amount.toNat + chunkBytes k := by
    change (x.l.amount + Buddy.size k).toNat = _
    rw [BitVec.toNat_add,Buddy.size_nat (by omega),Nat.mod_eq_of_lt noWrap]
  refine ⟨⟨ok.source.move rfl rfl,?_,?_,?_,fits⟩,rfl⟩
  · unfold Exact
    rw [amount,volume_same (m := (credit x a k).l) (n := Stock.insert x.l a k) rfl,
      volume_insert _ small,ok.target]
  · rw [amount]
    change x.g.amount.toNat + _ + _ = _
    omega
  intro p later many
  cases n with
  | zero => simp [credit,pending] at later
  | succ j =>
    simp only [credit,pending,Option.some.injEq] at later
    subst p
    rfl

theorem Account.series (ok : Account budget x)
    (steps : Caller.Series (model h) x a n y) : Account budget y ∧ y.g.amount = x.g.amount := by
  induction steps with
  | done => exact ⟨ok,rfl⟩
  | step one rest ih =>
    obtain ⟨mid,eq⟩ := ok.inserted (by decide) one
    obtain ⟨last,eq'⟩ := ih mid
    exact ⟨last,eq'.trans eq⟩

structure Flow (x y : View) (k : Nat) : Prop where
  decrease : y.g.amount.toNat ≤ x.g.amount.toNat
  bound : x.g.amount.toNat ≤ y.g.amount.toNat + chunkBytes k
  full : granted x.g k → x.g.amount.toNat = y.g.amount.toNat + chunkBytes k

theorem Flow.direct (eq : y.g.amount.toNat + consumed x.g k = x.g.amount.toNat) :
    Flow x y k := by
  rw [consumed] at eq
  split at eq <;> constructor <;> intros <;> first | contradiction | omega

theorem Account.run (ok : Account budget x) (small : k < 32)
    (steps : Caller.Eval (model h) x k y) : Account budget y ∧ Flow x y k := by
  induction steps with
  | empty miss _ =>
    obtain ⟨endState,eq⟩ := ok.allocate small miss
    exact ⟨endState,.direct eq⟩
  | @pair x y z u k miss more _ _ ih1 ih2 =>
    have failed : ¬granted x.g k := by
      intro hit
      have impossible := miss.2.1
      rw [ite_eq_left hit] at impossible
      cases impossible
    obtain ⟨mid,eq⟩ := ok.allocate small miss
    rw [consumed,ite_eq_right failed,Nat.add_zero] at eq
    obtain ⟨later,le1,bound1,_⟩ := ih1 mid (by omega)
    obtain ⟨last,le2,bound2,_⟩ := ih2 later (by omega)
    have dbl : chunkBytes k = chunkBytes (k-1) * 2 := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Split.double (k-1)
    exact ⟨last,by omega,by omega,fun hit => False.elim (failed hit)⟩
  | @small x y z k a hit fits send =>
    obtain ⟨mid,eq⟩ := ok.allocate small hit
    obtain ⟨last,same⟩ := mid.inserted fits send
    exact ⟨last,.direct (by rw [same,eq])⟩
  | @large x y z k a hit _ _ send =>
    obtain ⟨mid,eq⟩ := ok.allocate small hit
    obtain ⟨last,same⟩ := mid.series send
    exact ⟨last,.direct (by rw [same,eq])⟩

structure Balanced (g : Model) (y : View) : Prop where
  source : Exact y.g 32
  target : Exact y.l 18
  total : y.g.amount.toNat + y.l.amount.toNat = g.amount.toNat

theorem accounting (ok : Exact g 32) (small : k < 32)
    (steps : Caller.Eval (model h) (initial g) k y) (done : y.pending = none) :
    Balanced g y ∧ y.l.amount.toNat ≤ chunkBytes k ∧
      (granted g k → y.l.amount.toNat = chunkBytes k) := by
  obtain ⟨account,flow⟩ := (Account.start ok).run small steps
  have total := account.total
  rw [done,outstanding,Nat.add_zero] at total
  have bound : g.amount.toNat ≤ y.g.amount.toNat + chunkBytes k := flow.bound
  refine ⟨⟨account.source,account.target,total⟩,by omega,?_⟩
  intro hit
  exact Nat.add_left_cancel (total.trans (flow.full hit))

end M0.Runtime.Kspace.Pool.Transfer.Pools
