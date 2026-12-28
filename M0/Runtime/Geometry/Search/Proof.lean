import M0.Runtime.Geometry.Emit.Proof

/-! An arbitrary nonempty sequence of successful searches. Each search
certificate covers only reads and comparisons. The loop theorem supplies
the stores, count increment, and both back-edge and fall-through branches.
Consecutive output records may carry equal tags. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

structure Interval where
  lo : Nat
  hi : Nat
  tag : Addr
  code : List Site

def Interval.row (a : Interval) : Region := span a.lo a.hi (Store.value .sb a.tag)

def Interval.valid (a : Interval) (k : Nat) (dst : Bytes) : Prop :=
  ∀ (xs : Bytes) {n h : Addr} {s : Early.State},
    stageFor k (work xs dst) n (word a.lo) h s →
    ∃ t, Early.run cursor s a.code = some (emit,t) ∧
      preparedFor k (work xs dst) n (word a.lo) h (word a.hi) a.tag t

/-- The machine visits successive strictly increasing endpoints until the
upper bound is reached. The contents of the scratch buffer are arbitrary. -/
inductive Sweep (k : Nat) (dst : Bytes) (top : Nat) : Nat → List Interval → Prop where
  | last {a : Interval} (run : a.valid k dst) (lt : a.lo < a.hi) (eq : a.hi = top) :
      Sweep k dst top a.lo [a]
  | more {a : Interval} {rest : List Interval} (run : a.valid k dst) (lt : a.lo < a.hi)
      (ltTop : a.hi < top) (tail : Sweep k dst top a.hi rest) :
      Sweep k dst top a.lo (a :: rest)

def program (steps : List Interval) := steps.flatMap (fun a => a.code ++ push)

theorem Interval.execute {k : Nat} {dst : Bytes} {a : Interval}
    (step : a.valid k dst) (lt : a.lo < a.hi) {top : Nat}
    (high : a.hi ≤ top) (fits : top < 2^64) {i : Nat} (slot : i < 512)
    {xs : Bytes} {s : Early.State}
    (hs : stageFor k (work xs dst) (word i) (word a.lo) (word top) s)
    (counted : read xs 0x3000 8 = word i) :
    ∃ t, Early.run cursor s (a.code ++ push) = some ((if a.hi < top then cursor else exit),t) ∧
      stageFor k (work (appendRow i xs a.row) dst) (word (i+1)) (word a.hi) (word top) t ∧
      t.regs.get 28 = word i := by
  obtain ⟨u,run,pre⟩ := step _ hs
  refine chain run ?_
  let p : EmitSlot := ⟨i,slot,a.tag,decide (a.hi < top)⟩
  have last : bcond .BLTU (word a.hi) (word top) = p.more := by
    rw [bcond]
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt fits]
    exact decide_eq_true_iff.symm
  have q := emitSlot p xs dst pre counted last
  have sub : word a.hi - word a.lo = word (a.hi - a.lo) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (Nat.le_of_lt lt)
  rw [sub,after] at q
  simp only [p,decide_eq_true_eq] at q
  exact q

theorem Sweep.execute {k : Nat} {dst : Bytes} {x top : Nat} {steps : List Interval}
    (path : Sweep k dst top x steps) (fits : top < 2^64)
    {i : Nat} (cap : i + steps.length ≤ 512) {xs : Bytes} {s : Early.State}
    (hs : stageFor k (work xs dst) (word i) (word x) (word top) s)
    (counted : read xs 0x3000 8 = word i) :
    ∃ t, Early.run cursor s (program steps) = some (exit,t) ∧
      stageFor k (work (emitAll i xs (steps.map Interval.row)) dst)
        (word (i + steps.length)) (word top) (word top) t ∧
      t.regs.get 28 = word (i + steps.length - 1) := by
  induction path generalizing s i xs with
  | @last a step lt eq =>
    have slot : i < 512 := by simp only [List.length_singleton] at cap; omega
    have run := Interval.execute (a := a) step lt (Nat.le_of_eq eq) fits slot hs counted
    simpa only [program,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,
      List.map_nil,emitAll,List.length_cons,List.length_nil,Nat.add_sub_cancel,eq,
      Nat.lt_irrefl,ite_false] using run
  | @more a rest step lt hi _ ih =>
    simp only [List.length_cons] at cap
    have slot : i < 512 := by omega
    obtain ⟨t,run,st,_⟩ := Interval.execute (a := a) step lt (Nat.le_of_lt hi) fits slot hs counted
    rw [ite_eq_left hi] at run
    rw [show program (a :: rest) = (a.code ++ push) ++ program rest from rfl]
    refine chain run ?_
    have tail := ih (by omega) st (appendRow_count slot _ _)
    simpa only [List.map_cons,emitAll,List.length_cons,
      show i + 1 + rest.length = i + (rest.length + 1) by omega] using tail

end Search
end M0.Runtime.Geometry.Normalize
