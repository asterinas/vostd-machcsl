import M0.Runtime.Kspace.Pool.Transfer.Pools.Spec

/-! A computable projection of the transfer relation. This supplies the
next local allocation with its actual free lists. Termination follows
from the requested order, including on two recursive misses. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def send (x : View) (a : PAddr) : Nat → View
  | 0 => x
  | n+1 => send (credit x a 17) (a + Buddy.size 17) n

def execute (x : View) (k : Nat) : View :=
  let y := after x k
  if Serve.granted x.g k then
    let a := Serve.block x.g k
    if k < 18 then credit y a k else send y a (2^(k-17))
  else if k < 2 then y else execute (execute y (k-1)) (k-1)
termination_by k

variable {heap : Heap} {x y : View} {a : PAddr} {k : Nat}

theorem sent (series : Caller.Series (model heap) x a k y) : y = send x a k := by
  induction series with
  | done => rfl
  | step one _ ih =>
    rw [send,← one.2.2.2]
    exact ih

theorem result (steps : Caller.Eval (model heap) x k y) : y = execute x k := by
  induction steps with
  | @empty x y k miss stop =>
    have no : ¬ Serve.granted x.g k := by
      intro granted
      have eq := miss.2.1
      rw [ite_eq_left granted] at eq
      contradiction
    rw [execute,ite_eq_right no,ite_eq_left stop]
    exact miss.2.2.2
  | @pair x y z u k miss more _ _ left right =>
    have no : ¬ Serve.granted x.g k := by
      intro granted
      have eq := miss.2.1
      rw [ite_eq_left granted] at eq
      contradiction
    rw [execute,ite_eq_right no,ite_eq_right (Nat.not_lt.mpr more),← miss.2.2.2,← left,← right]
  | @small x y z k a hit fits one =>
    have eq := hit.2.1
    by_cases ok : Serve.granted x.g k
    · rw [ite_eq_left ok,Option.some.injEq] at eq
      rw [execute,ite_eq_left ok,ite_eq_left fits,← hit.2.2.2,← eq]
      exact one.2.2.2
    rw [ite_eq_right ok] at eq
    contradiction
  | @large x y z k a hit big _ many =>
    have eq := hit.2.1
    by_cases ok : Serve.granted x.g k
    · rw [ite_eq_left ok,Option.some.injEq] at eq
      rw [execute,ite_eq_left ok,ite_eq_right (Nat.not_lt.mpr big),← hit.2.2.2,← eq]
      exact sent many
    rw [ite_eq_right ok] at eq
    contradiction

end M0.Runtime.Kspace.Pool.Transfer.Pools
