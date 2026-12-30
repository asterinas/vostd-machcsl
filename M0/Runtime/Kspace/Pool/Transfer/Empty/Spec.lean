import M0.Runtime.Kspace.Pool.Transfer.Caller.Spec
import M0.Runtime.Kspace.Pool.GlobalSearch.Spec
import M0.Runtime.Kspace.Pool.Stock.Stored

/-! A concrete implementation of the callback interface for a source
with no multi-page chunks. Order zero is never queried by a positive
request. The local pool and its descriptor state can be arbitrary. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Empty
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

def allocSites := (GlobalCall.prologue ++ GlobalCall.check) ++ GlobalSearch.sites ++
  GlobalReturn.sites false
def rows := Transfer.rows ++ code allocSites

theorem size : rows.length = 135 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def Counts (m : Memory) :=
  ∀ j, 1 ≤ j → j < 32 → Word m (PushFront.field j 16) 8 0

theorem Counts.ofStock {b : BootConfig} {m : Memory} {model : Lists.Model}
    (stored : Stock.Stored b m model) (empty : ∀ j, 1 ≤ j → j < 32 → model.heads j = []) :
    Counts m := by
  intro j hj hi
  have length := (stored.bucket j hi).length
  rw [empty j hj hi] at length
  exact length

theorem Counts.stack {m n : Memory} (h : Counts m) (edit : Writes m n initStackPA initStackSize) :
    Counts n := by
  intro j lo hi
  exact edit.keep (h j lo hi) (.inl (Nat.le_trans (by decide +kernel)
    (Lists.fieldBounds hi (by decide : (16 : PAddr) ∈ [0,8,16,24])).1))

def model (m : Memory) (dst : PAddr) : Caller.Model Unit where
  src := Buddy.set
  dst := dst
  reserve := 192
  holds _ n := Counts n ∧ Writes m n initStackPA initStackSize
  stack h e := ⟨h.1.stack e,h.2.trans e⟩
  alloc _ k out _ := 0 < k ∧ out = none
  insert _ _ _ _ := False

theorem eval (m : Memory) (dst : PAddr) (k : Nat) (pos : 0 < k) :
    Caller.Eval (model m dst) () k () := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases stop : k+1 < 2
    · exact .empty ⟨pos,rfl⟩ stop
    exact .pair ⟨pos,rfl⟩ (by omega) (ih (by omega)) (ih (by omega))

structure Ready (s : State) (dst : PAddr) (d k : Nat) : Prop
    extends Args s Buddy.set dst (Stack.addr d) k where
  positive : 0 < k
  small : k < 32
  room : Caller.Room 192 d k
  space : Walk.StackSpace s.mem
  counts : Counts s.mem

structure Post (s t : State) (d : Nat) : Prop where
  regs : Caller.Restored s.regs t.regs
  stack : Caller.Effect s.mem t.mem d
  writes : Writes s.mem t.mem initStackPA initStackSize

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) : Binary.Contract GF where
  entry := Transfer.entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Transfer.Empty
