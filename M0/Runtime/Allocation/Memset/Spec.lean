import M0.Runtime.Allocation.CopyStep
import MachCSL.Binary.Function

/-! The aligned, zero-valued path of the linked memset. The extent and
return address are supplied by the caller. The doubleword loop works on
a sequence of writable spans or an isolated byte range. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks
open Iris Iris.BI

def loopPC := rv_pc% KA.memset [23]
def exitPC := rv_pc% KA.memset [26]
def stop (a : PAddr) (n : Nat) := wordAt (direct a) (n / 8)

def rows : Switch.Code :=
  memset_at0.rows ++ memset_at2.rows ++ memset_at12.rows ++ memset_at16.rows ++
  memset_at23.rows ++ memset_at26.rows ++ memset_at29.rows ++ memset_at37.rows

structure Region (bank : RamBank) (a : PAddr) (n : Nat) : Prop where
  inside : bank.contains a n
  mapped : a.toNat + n ≤ linearLimit
  aligned : a.toNat % 8 = 0
  minimum : 16 ≤ n
  complete : n % 8 = 0

structure Args (r : RegMap) (a ra : PAddr) (n : Nat) : Prop where
  link : r.get 1 = ra
  target : r.get 10 = direct a
  zero : r.get 11 = 0
  len : r.get 12 = BitVec.ofNat 64 n

def Preserves (r t : RegMap) := ∀ i : Reg, i < 12 ∨ 16 < i → t.get i = r.get i

structure Post (s t : State) : Prop where
  mem : t.mem = s.mem
  preserve : Preserves s.regs t.regs

variable {s t : State}

theorem Post.sp (h : Post s t) : t.regs.get 2 = s.regs.get 2 := h.preserve 2 (by decide)
theorem Post.gp (h : Post s t) : t.regs.get 3 = s.regs.get 3 := h.preserve 3 (by decide)
theorem Post.ra (h : Post s t) : t.regs.get 1 = s.regs.get 1 := h.preserve 1 (by decide)

theorem Preserves.keeps {r u : RegMap} (h : Preserves r u) : Keeps r u := by
  intro i hi
  exact h i (by change i.toNat < 12 ∨ 16 < i.toNat; omega)

theorem Post.keeps (h : Post s t) : Keeps s.regs t.regs := h.preserve.keeps

def Space (m : Memory) (a : PAddr) (n : Nat) :=
  ∀ i < n / 8, Has m (wordAt a i) 8

/-- The prefix already cleared, retaining the exact memory tail if the
destination was given separately as the leading span. -/
structure Cleared (a : PAddr) (n : Nat) (m t : Memory) (i : Nat) : Prop extends
    Writes m t a n where
  zero : ∀ k < i, Report.Word t (wordAt a k) 8 0
  frame : ∀ f rest, m = ⟨a,n,f⟩ :: rest → ∃ g, t = ⟨a,n,g⟩ :: rest

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (a ra : PAddr) (n : Nat) (f : Bytes) : Binary.Contract GF where
  entry := fillStart
  exitPC := ra
  code := rows
  pre := iprop(s.own cpu ∗ block a n f)
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu ∗ block a n (fun _ => 0)

end M0.Runtime.Allocation.Memset
