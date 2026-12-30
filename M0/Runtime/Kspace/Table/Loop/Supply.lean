import M0.Runtime.Kspace.Table.Loop.Context
import MachCSL.Binary.Bind
import M0.Runtime.Program

/-! The loop uses the child allocator through a single path contract.
A provider needs actual machine execution for each model transition.
In particular, the loop does not assume all 256 allocations can
succeed. A shorter sequence reaches the next unfilled entry. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}
variable {r : RegMap} {x : BitVec 32} {n : BitVec 16} {a : PAddr} {m m' : Memory} {len : Nat}

structure Supply (GF : BundledGFunctors) (α : Type) where
  code : Switch.Code
  assets : α → IProp GF
  ready : α → Memory → Prop
  acquired : α → PAddr → Memory → Prop
  take : α → PAddr → α → Prop

inductive Sequence {GF : BundledGFunctors} {α : Type} (w : Supply GF α) :
    α → List PAddr → α → Prop
  | nil {a : α} : Sequence w a [] a
  | cons {a a' z : α} {child : PAddr} {xs : List PAddr} (one : w.take a child a') (rest : Sequence w a' xs z) :
      Sequence w a (child :: xs) z

def cursor (i : Nat) := if i < 512 then Enter.loopPC else Leave.entry

def Cleared (f : Bytes) (i : Nat) :=
  ∀ j, i ≤ j → j < 512 → Enter.selected f j = 0

theorem Cleared.insertAt (h : Cleared f i) (a : PAddr) : Cleared (insert f i a) (i+1) := by
  intro j lower upper
  have eq := unchanged (i := i) (j := j) (f := f) (xs := [a]) (.inr lower)
  exact eq.trans (h j (by omega) upper)

theorem cleared (i : Nat) : Cleared (fun _ => 0) i := fun j _ _ => Enter.selectedZero j

variable [Board] {GF : BundledGFunctors} {α : Type} {w : Supply GF α}
    {a₀ a₁ a₂ : α} {xs : List PAddr}
    {hlc : HasLC} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {cpu : CPU}

def resources (w : Supply GF α) (cpu : CPU) (a : α) (root : PAddr) (f : Bytes) (s : State) :
    IProp GF := iprop((s.own cpu ∗ block root 4096 f) ∗ w.assets a)

def rows (w : Supply GF α) := Enter.body ++ (w.code ++ Advance.rows)

def Supplied (w : Supply GF α) (b : BootConfig) (r : RegMap) (root : PAddr) (d i : Nat)
    (x : BitVec 32) (l : BitVec 8) (n : BitVec 16) (a : α) (s : State) :=
  Iteration b r s root d i x l n ∧ w.ready a s.mem

def Filled (w : Supply GF α) (b : BootConfig) (s : State) (root child : PAddr) (d : Nat)
    (n : BitVec 16) (a : α) (t : State) :=
  AllocEntry.Returned b s t root child d n ∧ w.acquired a child t.mem

structure Calls (w : Supply GF α) (cpu : CPU) (cfg : MConf) (b : BootConfig)
    (rsw : Nat → BitVec 2) (root : PAddr) (d : Nat) (l : BitVec 8) : Prop where
  prepare : ∀ {a m m'}, w.ready a m → Writes m m' (physical (AllocEntry.top d)) 32 → w.ready a m'
  release : ∀ {a m m' child}, w.acquired a child m → Writes m m' (Unlock.flag b child) 1 →
    Word m' (Unlock.flag b child) 1 0 → w.ready a m'
  invoke : ∀ {a a' r s child f i x n}, w.take a child a' →
    Supplied w b r root d i x l n a s → l ≠ 1 → n.toNat ≤ i → Enter.selected f i = 0 →
    Enter.Args s root (AllocEntry.top d) i (Enter.selected f i) →
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.exitPC
      (resources w cpu a root f s) w.code Advance.entry
      iprop(∃ t : State, ⌜Filled w b s root child d n a' t⌝ ∗
        resources w cpu a' root (insert f i child) t)

end M0.Runtime.Kspace.Table.Loop
