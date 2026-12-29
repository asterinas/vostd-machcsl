import M0.Code.Advance
import M0.Runtime.Geometry.Search.Access
import M0.Runtime.Geometry.Emit.Proof

/-! A scan first finds a usable row. Its suffix contributes either the
lowest applicable discriminant or the next endpoint. Both suffix loops
compute their end pointer with the same unsigned high-half product. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

structure Context where
  k : Nat
  xs : Bytes
  dst : Bytes
  n : Addr
  x : Addr
  top : Addr

namespace Context

def mem (q : Context) := work q.xs q.dst

def regs (q : Context) (r : RegMap) := regsFor q.k r q.n q.x q.top

def frame (q : Context) := stageFor q.k q.mem q.n q.x q.top

def kept (q : Context) := restored q.k ∧ q.n = q.n ∧ q.x = q.x ∧ q.top = q.top ∧ q.mem = q.mem

theorem kept_ok (q : Context) : q.kept := ⟨restored_ok q.k,rfl,rfl,rfl,rfl⟩

theorem frame_eq {q : Context} {s : Early.State} (h : q.frame s) :
    q.regs s.regs = s.regs ∧ s.mem = q.mem :=
  ⟨regsFor_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1,h.2.2.2.2⟩

end Context

def tagScanPC := rv_next% base [155]
def tagMinPC := rv_next% base [178]
def boundPC := rv_next% base [193]
def boundScanPC := rv_next% base [197]
def boundMinPC := rv_next% base [225]

def wide (t : BitVec 8) : Addr := BitVec.setWidth 64 t
def byte (x : Addr) := applyWord (· &&& ·) x 0xff
def slt (x y : Addr) : Addr := if x.ult y then 1 else 0
def plus := applyWord (· + ·)

theorem byte_wide (t : BitVec 8) : byte (wide t) = wide t := by
  have h : ∀ i : Fin 256, byte (word i.val) = word i.val := by decide +kernel
  simpa [word,wide,BitVec.setWidth_eq] using h ⟨t.toNat,t.isLt⟩

theorem plus_eq (a b : Addr) : plus a b = a + b := applyWord_eq _ _ _

def widen (v : Addr) :=
  plus (withWord v (· <<< 4)) (withWord v (· <<< 3))

def remaining (n : Addr) :=
  let q := LeanRV64D.Functions.mult_to_bits_half .Unsigned .Unsigned n 0xaaaaaaaaaaaaaaab .High
  plus (applyWord (· &&& ·) q 0xfffffffffffffff0) (withWord (withWord q (· >>> 4)) (· <<< 3))

def limit (i n : Nat) (delta : Addr) :=
  plus (plus (plus (widen (word i)) destination) (remaining (word (n*24)))) delta

theorem limit_eq (i n : Nat) (h : i + n < 512) (d : Addr) :
    limit i n (24+d) = ptr (i + 1 + n) + d := by
  have scale : ∀ j : Fin 512,
      widen (word j.val) = word (j.val*24) ∧ remaining (word (j.val*24)) = word (j.val*24) := by
    decide +kernel
  have hi : widen (word i) = word (i*24) := (scale ⟨i,by omega⟩).1
  have hn : remaining (word (n*24)) = word (n*24) := (scale ⟨n,by omega⟩).2
  rw [limit,hi,hn,plus_eq,plus_eq,plus_eq,BitVec.add_comm _ destination,
    show i + 1 + n = i + n + 1 by omega,← ptr_succ,ptr,Nat.add_mul,word,word,word,
    BitVec.ofNat_add,BitVec.add_assoc destination,BitVec.add_assoc _ 24]

theorem inc (i : Nat) : plus (word i) 1 = word (i + 1) := by
  rw [plus_eq,word,word,BitVec.ofNat_add]
  rfl

theorem dec (n : Nat) : plus (word ((n+1)*24)) 0xffffffffffffffe8 = word (n*24) := by
  rw [plus_eq,Nat.add_mul,Nat.one_mul,word,word,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

structure Fold (α : Type) where
  test : Addr
  stop : Addr
  update : α → Region → α
  ops : α → Region → List Site
  invariant : Context → Nat → α → Early.State → Prop

namespace Fold

variable {α : Type}

def trace (f : Fold α) (acc : α) : List Region → List Site
  | [] => []
  | a :: rest => f.ops acc a ++ trace f (f.update acc a) rest

def pc (f : Fold α) (i k : Nat) := if i = k then f.stop else f.test

def Step (f : Fold α) (q : Context) : Prop :=
  ∀ {i : Nat} {a : Region} {acc : α} {s : Early.State}, i < q.k → q.k ≤ 512 →
    a.atOffset q.dst (i*24) → f.invariant q i acc s →
    ∃ t, Early.run f.test s (f.ops acc a) = some (f.pc (i+1) q.k,t) ∧
      f.invariant q (i+1) (f.update acc a) t

theorem execute {q : Context} {f : Fold α} (step : f.Step q) (cap : q.k ≤ 512)
    {i : Nat} {rs : List Region} (rows : Rows q.dst i rs) (len : i + rs.length = q.k)
    {acc : α} {s : Early.State} (hs : f.invariant q i acc s) :
    ∃ t, Early.run (f.pc i q.k) s (f.trace acc rs) = some (f.stop,t) ∧
      f.invariant q q.k (rs.foldl f.update acc) t := by
  induction rs generalizing i acc s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    exact ⟨s,by rw [pc,ite_eq_left rfl]; rfl,hs⟩
  | cons a rest ih =>
    simp only [List.length_cons] at len
    obtain ⟨ha,hr⟩ := rows
    obtain ⟨t,run,st⟩ := step (by omega) cap ha hs
    rw [trace,pc,ite_eq_right (by omega)]
    exact chain run (ih hr (by omega) st)

end Fold

end Search
end M0.Runtime.Geometry.Normalize
